################################################################################
# This file is part of the collection of computational tools used in the paper #
#                                                                              #
# Capacity of Non-separable Networks with Restricted Adversaries                #
#                                                                              #
# by Christopher Hojny, Altan B. Kilic, Sascha Kurz, and Alberto Ravgnani      #
#                                                                              #
# Author: Christopher Hojny                                                    #
#                                                                              #
#                                                                              #
# Description: This file provides a binary programming model to decide whether #
#              the a network derived from the generalized family introduced in #
#              the above-mentioned paper admits a network code of specified    #
#              size for a given size of an alphabet.                           #
#                                                                              #
################################################################################

import gurobipy as gp
import itertools
import argparse

def generate_strings(length, size_alpha):
    '''
    generates all possible strings of a specified length for alphabet {0,...,size_alpha - 1}
    length:     length of the strings
    size_alpha: size of the alphabet
    '''
    chars = range(size_alpha)
    return list(itertools.product(chars, repeat=length))

def are_parameters_valid(a, b, s, size_alpha, size_code):
    '''
    returns whether parameters for generalized network family are valid
    a:          parameter a
    b:          parameter b
    s:          parameter s
    size_alpha: size of alphabet
    size_code:  size of code
    '''

    if a < 1 or b < 0 or s < 1 or size_alpha < 2 or size_code < 2:
        return False
    return True
        

def run_model(s, a, b, n_codewords, size_alpha):
    '''
    builds and solves a binary program to decide whether a network from the generalized
    family admits a code of specified size for a given size of an alphabet
    s:           parameter s of network
    a:           parameter a of network
    b:           parameter b of network
    n_codewords: number of code words
    size_alpha:  size of alphabet
    '''

    # create Gurobi model
    m = gp.Model()

    #----------------------------------------------
    # define parameters of model
    #----------------------------------------------

    # we only allow for one attack of the adversary
    attack_strength = 1

    # define arc sets of graph
    arcs_s1 = list(range(a))
    arcs_s2 = list(range(a,a+s+b))
    arcs_1t = list(range(a+s+b,2*a+s+b))
    arcs_2t = list(range(2*a+s+b,2*a+2*s+b))

    # define vulnerable arcs and scenarios (i.e., possible attacks)
    vulnerable_arcs = arcs_s1 + arcs_s2
    scenarios = list(itertools.combinations(vulnerable_arcs, attack_strength))

    # define possible strings (the index provides the length of the strings)
    strings_A = generate_strings(a, size_alpha)
    strings_SB = generate_strings(s+b, size_alpha)
    strings_S = generate_strings(s, size_alpha)

    #----------------------------------------------
    # define variables of model
    #----------------------------------------------

    # define binary variables for code words (sufficient to define on input arcs)
    # var[c,arc,alph] = 1 iff code word "c" has symbol "alph" on arc "arc"
    codewords = dict()
    for c in range(n_codewords):
        for arc in vulnerable_arcs:
            for alph in range(size_alpha):
                lb = 0.0
                ub = 1.0

                # without loss of generality, the first code word is the 0-string
                if c == 0:
                    if alph == 0:
                        lb = 1.0
                    else:
                        ub = 0.0
                codewords[c,arc,alph] = m.addVar(vtype=gp.GRB.BINARY, name=f"c_{c}_arc{arc}_{alph}", lb=lb, ub=ub)

    # define binary variables being input to node 1 and node 2
    # var[c,scen,instring] = 1 iff code word "c" agrees on the non-attacked arcs under attack scenario "scen"
    # with input string "instring"
    y1 = dict()
    for c in range(n_codewords):
        for scen in scenarios:
            for instring in strings_A:
                y1[c,scen,instring] = m.addVar(vtype=gp.GRB.BINARY, name=f"y1_{c}_scen{scen}_{instring}")
    y2 = dict()
    for c in range(n_codewords):
        for scen in scenarios:
            for instring in strings_SB:
                y2[c,scen,instring] = m.addVar(vtype=gp.GRB.BINARY, name=f"y2_{c}_scen{scen}_{instring}")

    # define binary variables for functions at node 1 and node 2
    # var[instr,outstr] = 1 iff the function sends input "instr" to output "outstr"
    f1 = dict()
    for instr in strings_A:
        for outstr in strings_A:
            if instr == outstr:
                f1[instr,outstr] = m.addVar(vtype=gp.GRB.BINARY, name=f"f1_{instr}_{outstr}", lb=1.0, ub=1.0)
            else:
                f1[instr,outstr] = m.addVar(vtype=gp.GRB.BINARY, name=f"f1_{instr}_{outstr}", lb=0.0, ub=0.0)
    f2 = dict()
    for instr in strings_SB:
        for outstr in strings_S:
            f2[instr,outstr] = m.addVar(vtype=gp.GRB.BINARY, name=f"f2_{instr}_{outstr}")

    # introduce binary variable modeling possible images on arcs entering the sink
    # var[c,outstr,scen] = 1 iff the output of a node for code word "c" under scenario "scen" can be "outstr"
    z1 = dict()
    for c in range(n_codewords):
        for outstr in strings_A:
            for scen in scenarios:
                z1[c,outstr,scen] = m.addVar(vtype=gp.GRB.BINARY, name=f"z1_{c}_{outstr}_{scen}")
    z2 = dict()
    for c in range(n_codewords):
        for outstr in strings_S:
            for scen in scenarios:
                z2[c,outstr,scen] = m.addVar(vtype=gp.GRB.BINARY, name=f"z2_{c}_{outstr}_{scen}")

    #----------------------------------------------
    # define constraints of model
    #----------------------------------------------

    # for every code word, each arc has exactly one symbol
    for c in range(n_codewords):
        for arc in vulnerable_arcs:
            m.addConstr(gp.quicksum(codewords[c,arc,alph] for alph in range(size_alpha)) == 1, name=f"onesymbol{c}_{arc}")

    # link code words and y-variables: y-variable = 1 iff non-attacked arcs coincide with code word
    for c in range(n_codewords):
        for instr in strings_A:
            for scen in scenarios:
                non_attacked_arcs = [i for i in range(len(arcs_s1)) if not arcs_s1[i] in scen]
                M = len(non_attacked_arcs)
                m.addConstr(y1[c,scen,instr] >= gp.quicksum(codewords[c,arcs_s1[i],instr[i]] for i in non_attacked_arcs) - M + 1)
                for i in non_attacked_arcs:
                    m.addConstr(y1[c,scen,instr] <= codewords[c,arcs_s1[i],instr[i]])
        for instr in strings_SB:
            for scen in scenarios:
                non_attacked_arcs = [i for i in range(len(arcs_s2)) if not arcs_s2[i] in scen]
                M = len(non_attacked_arcs)
                m.addConstr(y2[c,scen,instr] >= gp.quicksum(codewords[c,arcs_s2[i],instr[i]] for i in non_attacked_arcs) - M + 1)
                for i in non_attacked_arcs:
                    m.addConstr(y2[c,scen,instr] <= codewords[c,arcs_s2[i],instr[i]])

    # define functions: every input has exactly one image
    for instr in strings_A:
        m.addConstr(gp.quicksum(f1[instr,outstr] for outstr in strings_A) == 1)
    for instr in strings_SB:
        m.addConstr(gp.quicksum(f2[instr,outstr] for outstr in strings_S) == 1)

    # link input to functions and their output
    for c in range(n_codewords):
        for outstr in strings_A:
            for scen in scenarios:
                for instr in strings_A:
                    m.addConstr(z1[c,outstr,scen] >= f1[instr,outstr]*y1[c,scen,instr])
                m.addConstr(z1[c,outstr,scen] <= gp.quicksum(f1[instr,outstr]*y1[c,scen,instr] for instr in strings_A))
    for c in range(n_codewords):
        for outstr in strings_S:
            for scen in scenarios:
                for instr in strings_SB:
                    m.addConstr(z2[c,outstr,scen] >= f2[instr,outstr]*y2[c,scen,instr])
                m.addConstr(z2[c,outstr,scen] <= gp.quicksum(f2[instr,outstr]*y2[c,scen,instr] for instr in strings_SB))

    # introduce variables for input to target and link variables
    output = dict()
    for c in range(n_codewords):
        for outstr1 in strings_A:
            for outstr2 in strings_S:
                for scen in scenarios:
                    output[c,outstr1,outstr2,scen] = m.addVar(vtype=gp.GRB.BINARY, name=f"output_{c}_{outstr1}_{outstr2}_{scen}")
                    m.addConstr(output[c,outstr1,outstr2,scen] == z1[c,outstr1,scen]*z2[c,outstr2,scen])

    # no ambiguities
    for c1 in range(n_codewords):
        for c2 in range(c1+1, n_codewords):
            for outstr1 in strings_A:
                for outstr2 in strings_S:
                    for scen1 in scenarios:
                        for scen2 in scenarios:
                            m.addConstr(output[c1,outstr1,outstr2,scen1] + output[c2,outstr1,outstr2,scen2] <= 1)

    # solve the problem
    m.optimize()

    # evaluate the solution
    print("############################################")
    print("#            EVALUATION OF MODEL           #")
    print("############################################")

    if m.Status == gp.GRB.INFEASIBLE or m.Status == gp.GRB.INF_OR_UNBD:
        print(f"No code of size {n_codewords} for parameters a={a}, b={b}, s={s} exists if the size of the alphabet is {size_alpha}.")
        return
    elif m.Status != gp.GRB.OPTIMAL:
        print("Inconclusive: Model is neither solved to optimality nor proven to be infeasible.")
        return

    # a solution has been found, display it
    print("code words")
    for c in range(n_codewords):
        print(f"  code word {c}")
        for arc in vulnerable_arcs:
            for alph in range(size_alpha):
                if codewords[c,arc,alph].X > 0.5:
                    print(f"    arc {arc}: {alph}")

    print("function node 1")
    for instr in strings_A:
        for outstr in strings_A:
            if f1[instr,outstr].X > 0.5:
                print(f"  {instr} -> {outstr}")
    print("function node 2")
    for instr in strings_SB:
        for outstr in strings_S:
            if f2[instr,outstr].X > 0.5:
                print(f"  {instr} -> {outstr}")
                          
                          
    # collect possible images, verify solution
    possible_imgs = {c: set() for c in range(n_codewords)}
    for c in range(n_codewords):
        for outstr1 in strings_A:
            for outstr2 in strings_S:
                for scen in scenarios:
                    if output[c,outstr1,outstr2,scen].X > 0.5:
                        possible_imgs[c].add((outstr1,outstr2))

    for c1 in range(n_codewords):
        for c2 in range(c1+1, n_codewords):
            if len(possible_imgs[c1].intersection(possible_imgs[c2])) > 0:
                print(f"Error: the code is ambiguous for code words {c1} and {c2}")
                print(f"possible input to target of code word {c1}: {possible_imgs[c1]}")
                print(f"possible input to target of code word {c2}: {possible_imgs[c2]}")
        

if __name__ == "__main__":

    # create a parser for arguments
    parser = argparse.ArgumentParser(description='finds a network code for the generalized network family or proves that none exists')
    parser.add_argument('--a', metavar='a', type=int, default=3, help='parameter a')
    parser.add_argument('--b', metavar='b', type=int, default=1, help='parameter b')
    parser.add_argument('--s', metavar='s', type=int, default=1, help='parameter s')
    parser.add_argument('--alpha', metavar='alpha', type=int, default=2, help='size of the alphabet')
    parser.add_argument('--code', metavar='code', type=int, default=2, help='size of the code')

    args = parser.parse_args()

    assert are_parameters_valid(args.a, args.b, args.s, args.alpha, args.code)

    run_model(args.s, args.a, args.b, args.code, args.alpha)
