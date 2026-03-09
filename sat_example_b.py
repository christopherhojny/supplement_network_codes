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
# Description: This file provides a SAT model to decide whether the member of  #
#              network family B with specification ([1,3], [1,2] admits a      #
#              network code of a specified size for a given size of an         #
#              alphabet.                                                       #
#                                                                              #
################################################################################

import sys
import itertools
from pysat.solvers import Solver

def generate_strings(length, size_alpha):
    '''
    generates all possible strings of a specified length for alphabet {0,...,size_alpha - 1}
    length:     length of the strings
    size_alpha: size of the alphabet
    '''
    chars = range(size_alpha)
    return list(itertools.product(chars, repeat=length))

def create_basic_sets(size_alpha, size_code):
    '''
    creates index sets that are used for building the SAT model
    size_alpha: size of the alphabet
    size_code:  size of the code
    '''

    n_direct_arcs = 1
    n_indirect_in_arcs = 3
    n_indirect_out_arcs = 2
    
    direct_arcs = [i for i in range(n_direct_arcs)]
    indirect_in_arcs = [i for i in range(n_direct_arcs, n_direct_arcs + n_indirect_in_arcs)]
    indirect_out_arcs = [i for i in range(n_direct_arcs + n_indirect_in_arcs, n_direct_arcs + n_indirect_in_arcs + n_indirect_out_arcs)]
    source_arcs = direct_arcs + indirect_in_arcs
    target_arcs = direct_arcs + indirect_out_arcs

    strings_direct_arcs = generate_strings(n_direct_arcs, size_alpha)
    strings_indirect_in_arcs = generate_strings(n_indirect_in_arcs, size_alpha)
    strings_indirect_out_arcs = generate_strings(n_indirect_out_arcs, size_alpha)

    scenarios = [tuple([i]) for i in source_arcs]

    return direct_arcs, indirect_in_arcs, indirect_out_arcs, source_arcs, target_arcs, strings_direct_arcs, strings_indirect_in_arcs, strings_indirect_out_arcs, scenarios

def equal_to_one_clause(solver, literals):
    '''
    adds clauses to a SAT model that, among a set of given literals, exactly one can take value TRUE
    solver:   SAT model
    literals: list of literals
    '''

    solver.add_clause(literals)
    for i in range(len(literals)):
        for j in range(i+1, len(literals)):
            solver.add_clause([-literals[i], -literals[j]])

def create_variables(size_alpha, size_code, direct_arcs, indirect_in_arcs,
                     indirect_out_arcs, source_arcs, target_arcs,
                     strings_direct_arcs, strings_indirect_in_arcs,
                     strings_indirect_out_arcs, scenarios):
    '''
    creates dictionaries of Boolean variables for SAT model
    size_alpha:                size of the alphabet
    size_code:                 size of the code
    direct_arcs:               arcs entering V1
    indirect_in_arcs:          arcs entering V2
    indirect_out_arcs:         arcs leaving V2
    source_arcs:               arcs leaving the source node
    target_arcs:               arcs entering the target node
    strings_direct_arcs:       all strings considered on arcs incident with V1
    strings_indirect_in_arcs:  all strings considered on arcs entering node V2
    strings_indirect_out_arcs: all strings considered on arcs leaving node V2
    scenarios:                 attack scenarios to be considered
    '''

    cnt = 0

    code_vars = dict()
    for c in range(size_code):
        for arc in source_arcs:
            for alph in range(size_alpha):
                cnt += 1
                code_vars[c,arc,alph] = cnt

    function_vars = dict()
    for in_str in strings_indirect_in_arcs:
        for out_str in strings_indirect_out_arcs:
            cnt += 1
            function_vars[in_str,out_str] = cnt

    possible_code_imgs_indirect = dict()
    for c in range(size_code):
        for in_str in strings_indirect_in_arcs:
            for scen in scenarios:

                cnt += 1
                possible_code_imgs_indirect[c,in_str,scen] = cnt

    possible_output_indirect = dict()
    for c in range(size_code):
        for out_str in strings_indirect_out_arcs:
            for scen in scenarios:

                cnt += 1
                possible_output_indirect[c,out_str,scen] = cnt

    return code_vars, function_vars, possible_code_imgs_indirect, possible_output_indirect
        
def create_code_conss(solver, code_vars, size_alpha, size_code, source_arcs):
    '''
    creates constraints modeling that every arc leaving the source takes exactly one symbol in each codeword
    solver:      SAT model
    code_vars:   dictionary of variables modeling the codewords
    size_alpha:  size of the alphabet
    size_code:   size of the code
    source_arcs: arcs leaving the source
    '''

    for c in range(size_code):
        for arc in source_arcs:
            equal_to_one_clause(solver, [code_vars[c,arc,alph] for alph in range(size_alpha)])

def create_function_conss(solver, function_vars, strings_indirect_in_arcs, strings_indirect_out_arcs):
    '''
    creates constraints modeling that every function at the intermediate nodes is well-defined
    solver:                    SAT model
    function_vars:             dictionary of variables modeling the functions
    strings_indirect_in_arcs:  all strings considered on arcs entering node V2
    strings_indirect_out_arcs: all strings considered on arcs leaving node V2
    '''

    for in_str in strings_indirect_in_arcs:
        equal_to_one_clause(solver, [function_vars[in_str,out_str] for out_str in strings_indirect_out_arcs])

def link_code_imgs_and_scenarios(solver, code_vars, possible_code_imgs_indirect, size_code, size_alpha, direct_arcs, indirect_in_arcs, scenarios, strings_indirect_in_arcs):
    '''
    creates constraints that define possible symbols on arcs leaving V1 and V2 due to attack (depending on received input)
    solver:                      SAT model
    code_vars:                   dictionary of variables modeling code words
    possible_code_imgs_indirect: dictionary of variables modeling possible images on arcs entering V2
    size_code:                   size of the code
    size_alpha:                  size of the alphabet
    direct_arcs:                 arcs entering V1
    indirect_in_arcs:            arcs entering V2
    scenarios:                   attack scenarios to be considered
    strings_indirect_in_arcs:    all strings considered on arcs entering V2
    '''

    for c in range(size_code):
        for scen in scenarios:

            nonattacked_indirect_arcs = [arc for arc in indirect_in_arcs if not arc in scen]

            # input-images are only possible if they agree on non-attacked arcs
            for arc in nonattacked_indirect_arcs:
                pos_arc = arc - len(direct_arcs)
                for alph in range(size_alpha):                        
                    for in_str in strings_indirect_in_arcs:
                        if in_str[pos_arc] != alph:
                            solver.add_clause([-code_vars[c,arc,alph], -possible_code_imgs_indirect[c,in_str,scen]])
    
            # if all non-attacked arcs agree with the string, the input-image is selected
            for in_str in strings_indirect_in_arcs:
                clause = [possible_code_imgs_indirect[c,in_str,scen]]
                for arc in nonattacked_indirect_arcs:
                    pos_arc = arc - len(direct_arcs)
                    clause += [-code_vars[c,arc,in_str[pos_arc]]]
                solver.add_clause(clause)

def link_input_output_function(solver, possible_code_imgs_indirect, possible_output_indirect, function_vars, size_code, strings_indirect_in_arcs, strings_indirect_out_arcs, scenarios):
    '''
    creates constraints ensuring that the output of V2 is linked with the possible inputs
    solver:                      SAT model
    possible_code_imgs_indirect: dictionary of variables modeling possible images on arcs entering V2
    possible_output_indirect:    dictionary of variables modeling possible images on arcs leaving V2
    function_vars:               dictionary of variables modeling the functions
    size_code:                   size of the code
    strings_indirect_in_arcs:    all strings considered on arcs entering V2
    strings_indirect_out_arcs:   all strings considered on arcs leaving V2
    scenarios:                   attack scenarios to be considered
    '''

    for c in range(size_code):
        for out_str in strings_indirect_out_arcs:
            for scen in scenarios:
                for in_str in strings_indirect_in_arcs:
                    clause = [possible_output_indirect[c,out_str,scen], -possible_code_imgs_indirect[c,in_str,scen], -function_vars[in_str,out_str]]
                    solver.add_clause(clause)

def ensure_no_weak_ambiguities(solver, code_vars, possible_output_indirect, size_code, size_alpha, strings_indirect_out_arcs, scenarios):
    '''
    adds constraints removing some ambiguities
    solver:                    SAT model
    code_vars:                 dictionary of variables modeling code words
    possible_output_indirect:  dictionary of variables modeling possible images on arcs leaving V2
    size_code:                 size of the code
    size_alpha:                size of the alphabet
    strings_indirect_out_arcs: all strings considered on arcs leaving V2
    scenarios:                 attack scenarios to be considered
    '''

    # these constraints are not in full generality (tailored to specific network)
    for c1 in range(size_code):
        for c2 in range(c1 + 1, size_code):
            for scen in scenarios:
                if scen == (0,):
                    for out_str in strings_indirect_out_arcs:
                        solver.add_clause([-possible_output_indirect[c1,out_str,scen], -possible_output_indirect[c2,out_str,scen]])
                else:
                    for alph in range(size_alpha):
                        for out_str in strings_indirect_out_arcs:
                            solver.add_clause([-code_vars[c1,0,alph], -code_vars[c2,0,alph], -possible_output_indirect[c1,out_str,scen], -possible_output_indirect[c2,out_str,scen]])

def ensure_no_ambiguities(solver, code_vars, possible_output_indirect, size_code, size_alpha, strings_indirect_out_arcs, scenarios):
    '''
    adds constraints removing all ambiguities
    solver:                    SAT model
    code_vars:                 dictionary of variables modeling code words
    possible_output_indirect:  dictionary of variables modeling possible images on arcs leaving V2
    size_code:                 size of the code
    size_alpha:                size of the alphabet
    strings_indirect_out_arcs: all strings considered on arcs leaving V2
    scenarios:                 attack scenarios to be considered
    '''
    # these constraints are not in full generality (tailored to specific network)
    for c1 in range(size_code):
        for c2 in range(c1 + 1, size_code):
            for s1 in range(len(scenarios)):
                scen1 = scenarios[s1]
                for s2 in range(len(scenarios)):
                    scen2 = scenarios[s2]

                    if s1 == 0 or s2 == 0:
                        for out_str in strings_indirect_out_arcs:
                            solver.add_clause([-possible_output_indirect[c1,out_str,scen1], -possible_output_indirect[c2,out_str,scen2]])
                    else:
                        for alph in range(size_alpha):
                            for out_str in strings_indirect_out_arcs:
                                solver.add_clause([-code_vars[c1,0,alph], -code_vars[c2,0,alph], -possible_output_indirect[c1,out_str,scen1], -possible_output_indirect[c2,out_str,scen2]])
            

def get_code(solution, code_vars, function_vars, possible_code_imgs_indirect, possible_output_indirect, size_alpha, size_code, source_arcs,
             strings_indirect_in_arcs, strings_indirect_out_arcs, scenarios):
    '''
    extracts codewords and functions from a solution of the SAT model
    solution:                    list containing the solution of the SAT model
    code_vars:                   dictionary of variables modeling code words
    function_vars:               dictionary of variables modeling the functions
    possible_code_imgs_indirect: dictionary of variables modeling possible images on arcs entering V2
    possible_output_indirect:    dictionary of variables modeling possible images on arcs leaving V2
    size_alpha:                  size of the alphabet
    size_code:                   size of the code
    source_arcs:                 arcs leaving the source
    strings_indirect_in_arcs:    all strings considered on arcs entering V2
    strings_indirect_out_arcs:   all strings considered on arcs leaving V2
    scenarios:                   attack scenarios to be considered
    '''

    for c in range(size_code):
        print(f"code word {c}")
        for arc in source_arcs:
            for alph in range(size_alpha):
                if solution[code_vars[c,arc,alph] - 1] > 0:
                    print(f"\tarc {arc} --> {alph}")

    print("\nfunction")
    for in_str in strings_indirect_in_arcs:
        for out_str in strings_indirect_out_arcs:
            if solution[function_vars[in_str,out_str] - 1] > 0:
                print(f"\t{in_str} --> {out_str}")

    possible_images = []
    for c in range(size_code):
        imgs = set()
        for scen in scenarios:
            for out_str in strings_indirect_out_arcs:
                if solution[possible_output_indirect[c,out_str,scen] - 1] > 0:
                    if scen == (0,):
                        for alph in range(size_alpha):
                            img = tuple([alph] + list(out_str))
                            imgs.add(img)
                    else:
                        direct = 0
                        for alph in range(size_alpha):
                            if solution[code_vars[c,0,alph] - 1] > 0:
                                direct = alph
                                break
                        img = tuple([direct] + list(out_str))
                        imgs.add(img)

        possible_images.append(imgs)

    for c1 in range(size_code):
        for c2 in range(c1+1, size_code):
            if len(possible_images[c1].intersection(possible_images[c2])):
                print(f"ERROR: code words {c1} and {c2} overlap")
                print(possible_images[c1])
                print(possible_images[c2])
                        
    # print("\npossible inputs")
    # for scen in scenarios:
    #     print(f"Scenario {scen}")
    #     for c in range(size_code):
    #         for in_str in strings_indirect_in_arcs:
    #             if solution[possible_code_imgs_indirect[c,in_str,scen] - 1]> 0:
    #                 print(f"{c}: {in_str}")

def create_model(size_alpha, size_code):
    '''
    creates the SAT model for deciding whether a network code exists
    size_alpha: size of the alphabet
    size_code:  size of the code
    '''

    direct_arcs, indirect_in_arcs, indirect_out_arcs,\
    source_arcs, target_arcs, strings_direct_arcs,\
    strings_indirect_in_arcs, strings_indirect_out_arcs,\
    scenarios = create_basic_sets(size_alpha, size_code)

    solver = Solver(name="g4") # Glucose4 solver

    print("build model")
    code_vars, function_vars, possible_code_imgs_indirect, possible_output_indirect =\
        create_variables(size_alpha, size_code, direct_arcs, indirect_in_arcs,
                         indirect_out_arcs, source_arcs, target_arcs,
                         strings_direct_arcs, strings_indirect_in_arcs,
                         strings_indirect_out_arcs, scenarios)

    create_code_conss(solver, code_vars, size_alpha, size_code, source_arcs)
    create_function_conss(solver, function_vars, strings_indirect_in_arcs, strings_indirect_out_arcs)
    link_code_imgs_and_scenarios(solver, code_vars, possible_code_imgs_indirect, size_code, size_alpha,
                                 direct_arcs, indirect_in_arcs, scenarios, strings_indirect_in_arcs)
    link_input_output_function(solver, possible_code_imgs_indirect, possible_output_indirect,
                               function_vars, size_code, strings_indirect_in_arcs,
                               strings_indirect_out_arcs, scenarios)
    ensure_no_ambiguities(solver, code_vars, possible_output_indirect, size_code, size_alpha,
                          strings_indirect_out_arcs, scenarios)
    
    
    print("solve model")
    is_feasible = solver.solve()
    if is_feasible:
        solution = solver.get_model()
        get_code(solution, code_vars, function_vars, possible_code_imgs_indirect, possible_output_indirect, size_alpha, size_code, source_arcs,
                 strings_indirect_in_arcs, strings_indirect_out_arcs, scenarios)
    else:
        print("problem is infeasible")

if __name__ == "__main__":

    size_alpha = int(sys.argv[1])
    size_code = int(sys.argv[2])

    create_model(size_alpha, size_code)
