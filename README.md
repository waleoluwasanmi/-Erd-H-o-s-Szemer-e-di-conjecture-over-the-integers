This project implements an ongoing tracking of computer assisted validations of the manuscript "Algorithmic Complexity Bounds for Sum-Product Set Constructions"
with DOI:Algorithmic Complexity Bounds for Sum-Product Set Constructions and currently hosted at https://zenodo.org/records/24481205.

Below is short abstract of the manuscript:

We introduce a framework for analyzing the simultaneous growth of sum and product spaces $\{A+A, \; A \cdot A\}$ over finite subsets of $\mathbb{Z}$. We \emph{model} the combinatorics of arithmetic interactions as basic operational units of deterministic  constructions. The model so obtained is defined to use and extend standard combinatorial information and methods in computationally structured ways. Our framework thus shifts the analytical burden of computing lower bounds, from low-level arithmetic properties, to higher-level data structures and \emph{energy flows} described by well-defined asymptotics. The resulting algorithmic structure $\mathfrak A$ operates on the base set $A \subset \mathbb{Z}, \quad |A| = N$, as a coordinated \emph{system of (sub)sets} 
$$[\phi(A)_1, \cdots , \phi(A)_M], \text{ } M = N^{1 + \delta}, 0 \le \delta < 1.$$
We show that the \emph{coarse internal topology} of $\mathfrak A$ is completely analyzable via the utilization of algebraic orbit structures embedded in projective space. Ultimately, we use this analysis to address the Erd\H{o}s-Szemer\'{e}di conjecture over $\mathbb{Z}$.  The overall framework is subsequently shown to be portable to $\mathbb{Q}$, where spatial orders and bounds remain algebraically controlled. Under certain technical conditions, the obtained results also transfer to the bounded degree field setting. In all three cases thus analyzed, we obtain a positive resolution of the lower bound stated conjecturally. Particularly, we obtain the bound:
$$
\max\{|A+A|,|AA|\} \geq N^2\exp\!\left(-C\frac{\log N}{\log\log N}\right)
$$
for a sufficiently large constant $C$ and all sufficiently large $N$. The proof keeps setup cost, losses, piecewise continuations, and final charges as distinct but compatible parts of one \textbf{Write}--\textbf{Read} mechanism. The resulting scale is compatible with the classical Erd\H{o}s--Szemer\'edi upper constructions and gives a quantitative orbit-cost formulation of the integer sum--product problem.
