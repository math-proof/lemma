# Répertoire de théorèmes algorithmiques

Un énoncé est une proposition [Lean](https://lean-lang.org/), et sa preuve est un programme qui passe le contrôle de types. C'est le *programme comme preuve*, au sens de la correspondance de Curry–Howard : un trou ne se comble pas par « évidemment », « il est facile de voir » ou « sans perte de généralité ». Les réels et les hyperréels sont exacts, donc ces preuves n'héritent pas des arrondis du code en virgule flottante.

La bibliothèque contient <label id="count">5000</label> théorèmes établis (<label id="lines">100000</label> lignes de code Lean), disponibles pour la dérivation interactive et la consultation. Domaines principaux :

* [Bool](../?lemma=Bool) Logique propositionnelle et opérations booléennes
* [Fin](../?lemma=Fin) Algèbre élémentaire sur des indices finis
* [Nat](../?lemma=Nat) Algèbre élémentaire des entiers naturels
  - [Dernier théorème de Fermat](../?lemma=Nat.AddPowS.ne.Pow.Ge_3)
* [Int](../?lemma=Int) Algèbre élémentaire des entiers relatifs
* [Rat](../?lemma=Rat) Algèbre élémentaire des rationnels
* [Real](../?lemma=Real) Algèbre et analyse réelle, p. ex. :
  - [inégalité de Jensen](../?lemma=Real.LeSum_Mul.of.EqSumRange__1.All_Ge_0.All_In_Icc.All_Gt0Deriv2.ContinuousOn_Icc)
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

Brancher une **dynamo pour la pensée** : énoncer une propriété algorithmique comme proposition, puis la prouver pas à pas. Les lemmes déjà dans la bibliothèque se retrouvent et se réutilisent, sans réécrire le même argument. Chaque preuve reste dans l'éditeur, avec ses commentaires, le source Lean et le LaTeX présentés ensemble.

La bibliothèque est une référence Lean 4 consultable, pour les étudiants et les chercheurs, pour qui conçoit et analyse des algorithmes, et pour qui lit une preuve formalisée en cours ou en autodidacte.
