# Formalized Scientific Knowledge Base

This knowledge base provides semantic formula search and knowledge graph visualization (a graph showing the logical dependencies between concepts). Based on the idea of programs as proofs, each theorem comes with a [Lean](https://lean-lang.org/) proof, whose reasoning is free from natural-language ambiguities such as “obviously,” “it is easy to see,” “similarly,” “in general,” “and so on,” “conversely,” “in summary,” and “without loss of generality.”

The library currently contains <label id="count">50000</label> proved theorems (<label id="lines">10000000</label> lines of Lean) for interactive derivation, covering:

* [Bool](../?lemma=Bool) Elementary logical (Boolean) operations
* [Fin](../?lemma=Fin) Elementary algebra of finite sets of natural numbers
* [Nat](../?lemma=Nat) Elementary algebra of natural numbers
  - [Fermat’s Last Theorem](../?lemma=Nat.AddPowS.ne.Pow.Ge_3)
* [Int](../?lemma=Int) Elementary algebra of integers
* [Rat](../?lemma=Rat) Elementary algebra of rationals
* [Real](../?lemma=Real) Algebra and real analysis, e.g.:
  - [Jensen's inequality](../?lemma=Real.LeSum_MulGet.EqSum_Get.All_GeGet.All_In_Icc.All_Gt0Deriv.ContinuousOn_Icc)
* [Hyperreal](../?lemma=Hyperreal) Nonstandard analysis
* [Complex](../?lemma=Complex) Complex analysis, e.g.:
  - [Fully Radical Solution of the Quartic Equation over ℂ](md/arxiv/quartic_equation/main.pdf)
  - [closed form of homogeneous linear recurrence with constant coefficients](../?lemma=Complex.Any_All_Eq_Dot_MulDescFactorial.of.All_Eq_Dot)
  - [Mersenne's law](../?lemma=Complex.Eq_Mul_SqrtDiv.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.All_Eq_MulMul_Sin_Cos)
  - [catenary](../?lemma=Complex.Any_Eq_AddMul_CoshDivSub.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.ContDiff_2.Differentiable)
* [Set](../?lemma=Set) Set theory
* [Finset](../?lemma=Finset) Finite set theory, e.g.:
  - [k-means clustering](../?lemma=Finset.LtAddSumS_SquareSub_DivSum.of.LtAbsSSub_DivSum.NotIn.In.GtCard_0)
* [List](../?lemma=List) Finite list theorems
* [Vector](../?lemma=Vector) One-dimensional vector theorems
* [Matrix](../?lemma=Matrix) Matrix theory, e.g.:
  - [Okishio's theorem](../?lemma=Matrix.Any_And_EqSMul_VecMul_UpdateCol.of.IsIrreducibleUpdateColAdd_Dot.LtDot_Add_SMul.EqSMul.All_Gt_0)
  - [Cholesky decomposition](../?lemma=Matrix.Eq_Mul_Adjoint.of.All_Eq_Ite__Ite_Sqrt_0.All_Lt0Dot_MulVec.EqAdjoint), [PLU decomposition](../?lemma=Matrix.EqMul_T_1.IsLowerTriangular.IsUpperTriangular.EqMulS)
  - [Lean 4-Checked Identities for One-Dimensional Rotary Position Embeddings](md/arxiv/rope/main.pdf)
  - [Formal Verification of KV-Cache Correctness for Sliding-Window Causal Attention](md/arxiv/kv_cache/main.pdf)
* [Tensor](../?lemma=Tensor) Formal tensor calculus, semantically equivalent to **torch.Tensor**, for formal verification of deep-learning algorithms
  - [ArXiv papers on Hugging Face Transformers models](md/arxiv/myhz0606/)
* [Random](../?lemma=Random) Probability theory and stochastic processes, e.g.:
  - [sum of independent Gaussians](../?lemma=Random.Distributed_GaussianRealSumS.All_Distributed_GaussianReal_SquareGet.All_IndepGetS), [𝒳²(n)](../?lemma=Random.DistributedSum_Square_ChiSquare.All_Distributed_GaussianReal01.All_IndepGetS), [Fisher](../?lemma=Random.Distributed_FisherReal_Mul_Sub_1.All_And_Distributed_GaussianReal_Square.Gt_1.Gt_1), [weak law of large numbers](../?lemma=Random.EqLim_Prob_BraceLtAbsSubDivSum_Get.All_EqVar_Get.All_EqExpect_Get.All_IndepGetS.All_MemLp_2Pi.All_PSpacePiGet), [Cramér](../?lemma=Random.SatisfiesLDP_EmpiricalMeanLawPi_CramerRateFromSanov.of.All_BddAbove.HasFiniteMGF)
  - [naive Bayes document classification](../?lemma=Random.ArgMax_Prob_CondGetS.eq.ArgMax_Mul_Prod_Prob_CondGetS.All_FunctionLt0_Function_CondIndepGetS)
  - [Lean 4 Descriptions of Markov Models: from CRF to PPO](md/arxiv/ppo/main.pdf)

-------
Plug in a **dynamo for thinking**: express ideas from mathematics, physics, and chemistry as propositions and prove them step by step. Each theorem is presented side by side in three integrated forms: Markdown annotations, LaTeX formulas, and Lean code.

Proof is the bridge from knowing to understanding. This theorem library is a searchable Lean 4 reference for science and engineering students, researchers, algorithm engineers, and anyone who enjoys logical reasoning and understanding how and why concepts hold.
<br><br>
