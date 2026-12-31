# Base de connaissances scientifiques formalisées

Cette base de connaissances propose une recherche sémantique de formules et une visualisation du graphe de connaissances (un graphe des relations de dépendance logique entre les notions). Fondée sur le principe du programme comme preuve, elle fournit pour chaque théorème une démonstration en [Lean](https://lean-lang.org/), exempte des ambiguïtés du langage naturel telles que « évidemment », « il est facile de voir », « de même », « en général », « et ainsi de suite », « réciproquement », « en résumé » et « sans perte de généralité ».

La bibliothèque contient <label id="count">50000</label> théorèmes établis (<label id="lines">10000000</label> lignes de code Lean), disponibles pour la dérivation interactive et la consultation. Domaines principaux :

* [Bool](../?lemma=Bool) Logique propositionnelle et opérations booléennes
* [Fin](../?lemma=Fin) Algèbre élémentaire sur des indices finis
* [Nat](../?lemma=Nat) Algèbre élémentaire des entiers naturels
  - [Dernier théorème de Fermat](../?lemma=Nat.AddPowS.ne.Pow.Ge_3)
* [Int](../?lemma=Int) Algèbre élémentaire des entiers relatifs
* [Rat](../?lemma=Rat) Algèbre élémentaire des rationnels
* [Real](../?lemma=Real) Algèbre et analyse réelle, p. ex. :
  - [inégalité de Jensen](../?lemma=Real.LeSum_MulGet.EqSum_Get.All_GeGet.All_In_Icc.All_Gt0Deriv.ContinuousOn_Icc)
* [Hyperreal](../?lemma=Hyperreal) Analyse non standard
* [Complex](../?lemma=Complex) Analyse complexe, p. ex. :
  - [Fully Radical Solution of the Quartic Equation over ℂ](md/arxiv/quartic_equation/main.pdf)
  - [forme fermée d'une récurrence linéaire homogène à coefficients constants](../?lemma=Complex.Any_All_Eq_Dot_MulDescFactorial.of.All_Eq_Dot)
  - [loi de Mersenne](../?lemma=Complex.Eq_Mul_SqrtDiv.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.All_Eq_MulMul_Sin_Cos)
  - [chaînette](../?lemma=Complex.Any_Eq_AddMul_CoshDivSub.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.ContDiff_2.Differentiable)
* [Set](../?lemma=Set) Théorie des ensembles
* [Finset](../?lemma=Finset) Ensembles finis, p. ex. :
  - [clustering k-means](../?lemma=Finset.LtAddSumS_SquareSub_DivSum.of.LtAbsSSub_DivSum.NotIn.In.GtCard_0)
* [List](../?lemma=List) Théorie des listes
* [Vector](../?lemma=Vector) Vecteurs (tenseurs unidimensionnels)
* [Matrix](../?lemma=Matrix) Théorie des matrices, p. ex. :
  - [théorème d'Okishio](../?lemma=Matrix.Any_And_EqSMul_VecMul_UpdateCol.of.IsIrreducibleUpdateColAdd_Dot.LtDot_Add_SMul.EqSMul.All_Gt_0)
  - [décomposition de Cholesky](../?lemma=Matrix.Eq_Mul_Adjoint.of.All_Eq_Ite__Ite_Sqrt_0.All_Lt0Dot_MulVec.EqAdjoint), [décomposition PLU](../?lemma=Matrix.EqMul_T_1.IsLowerTriangular.IsUpperTriangular.EqMulS)
  - [Lean 4-Checked Identities for One-Dimensional Rotary Position Embeddings](md/arxiv/rope/main.pdf)
  - [Formal Verification of KV-Cache Correctness for Sliding-Window Causal Attention](md/arxiv/kv_cache/main.pdf)
* [Tensor](../?lemma=Tensor) Calcul tensoriel formalisé, sémantiquement aligné sur **torch.Tensor**, pour la spécification et la vérification formelle d'algorithmes d'apprentissage profond
  - [Articles arXiv sur les modèles Hugging Face Transformers](md/arxiv/myhz0606/)
* [Random](../?lemma=Random) Probabilités et processus stochastiques, p. ex. :
  - [somme de gaussiennes indépendantes](../?lemma=Random.Distributed_GaussianRealSumS.All_Distributed_GaussianReal_SquareGet.All_IndepGetS), [𝒳²(n)](../?lemma=Random.DistributedSum_Square_ChiSquare.All_Distributed_GaussianReal01.All_IndepGetS), [Fisher](../?lemma=Random.Distributed_FisherReal_Mul_Sub_1.All_And_Distributed_GaussianReal_Square.Gt_1.Gt_1), [loi faible des grands nombres](../?lemma=Random.EqLim_Prob_BraceLtAbsSubDivSum_Get.All_EqVar_Get.All_EqExpect_Get.All_IndepGetS.All_MemLp_2Pi.All_PSpacePiGet), [Cramér](../?lemma=Random.SatisfiesLDP_EmpiricalMeanLawPi_CramerRateFromSanov.of.All_BddAbove.HasFiniteMGF)
  - [classification de documents naïve bayésienne](../?lemma=Random.ArgMax_Prob_CondGetS.eq.ArgMax_Mul_Prod_Prob_CondGetS.All_FunctionLt0_Function_CondIndepGetS)
  - [Lean 4 Descriptions of Markov Models: from CRF to PPO](md/arxiv/ppo/main.pdf)

-------

Brancher une **dynamo pour la pensée** : formuler des connaissances en mathématiques, en physique et en chimie sous forme de propositions, puis les démontrer pas à pas. Chaque théorème est présenté côte à côte sous trois formes complémentaires : commentaires Markdown, formules LaTeX et code Lean.

La démonstration est le pont entre le savoir et la compréhension. Cette bibliothèque de théorèmes est un ouvrage de référence Lean 4 consultable, destiné aux étudiants en sciences et en ingénierie, aux chercheurs, aux ingénieurs en algorithmique et à toute personne qui aime raisonner avec logique et comprendre les tenants et aboutissants des connaissances.
