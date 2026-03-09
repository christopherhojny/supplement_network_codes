This repository contains code used in the article

**Capacity of Non-separable Networks with Restricted Adversaries**

by Christopher Hojny, Altan B. K&#x131;l&#x131;&ccedil;,
Sascha Kurz, and Alberto Ravagani.

This README provides information about the structure of the code
and how it can be used.

## Using the Code

The repository contains two independent programs to determine the
maximum size of a network code for specific networks, which we
describe in turn.

### Proof of Proposition 3.3 (1)

To prove Proposition 3.3 (1), we used a SAT model. The corresponding script is
<code>sat_example_b.py</code> and receives as input two positive integers:
the size of the alphabet and the size of the code.

An exemplary call of the script looks like

    	 ./sat_example_b.py 4 10

This script requires the Python module <code>pysat</code> as well as
<code>sys</code> and <code>itertools</code>.

### Generalized Family of Section 4

To decide whether a network code of a specified size for a given
alphabet exists for a graph from the generalized family introduced
in Section 4 of the above-mentioned paper, the Python
script <code>model_generalized_family.py</code> can be called.
The script receives the following input:

- <code>--a</code> parameter a of the network 
- <code>--b</code> parameter b of the network 
- <code>--s</code> parameter s of the network 
- <code>--alpha</code> size of the alphabet
- <code>--code</code> number of code words

An examplary call of the script looks like

    	 ./model_generalized_family.py --a 3 --b 1 --s 2 --alpha 2 --code 7

When the code terminates, it either reports ``No code of size ... for parameters a=..., b=..., s=.. exists if the size of the alphabet is ...``
or it provides the code words as well as the functions at the inner nodes of the network
or it reports ``Inconclusive: Model is neither solved to optimality nor proven to be infeasible.``.
The latter only happens if the program is interrupted before finding a solution or proving infeasibility.

To run the program, the additional software Gurobi and its Python interface
are needed. Moreover, the Python modules <code>itertools</code> and
<code>argparse</code> need to be available.
