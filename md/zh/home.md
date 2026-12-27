# 算法定理库

命题是一条 [Lean](https://lean-lang.org/) 语句，证明是一段能通过类型检查的程序。这就是 *程序即证明*（Curry–Howard 对应）：推导中的空缺不用「显然，易知，同理，一般地，以此类推，反之亦然，综上所述，不失一般性」来填补。实数与超实数按精确语义处理，因此这些证明不带入普通浮点代码的舍入误差。

目前库中收录 <label id="count">5000</label> 条已证定理（<label id="lines">100000</label> 行 Lean 代码），供交互式推导与查阅，覆盖：

* [Bool](../?lemma=Bool) 命题逻辑与布尔运算
* [Fin](../?lemma=Fin) 有限索引初等代数
* [Nat](../?lemma=Nat) 自然数初等代数
  - [费马大定理](../?lemma=Nat.AddPowS.ne.Pow.Ge_3)
* [Int](../?lemma=Int) 整数初等代数
* [Rat](../?lemma=Rat) 有理数初等代数
* [Real](../?lemma=Real) 实分析，例：
  - [Jensen 不等式](../?lemma=Real.LeSum_Mul.of.EqSumRange__1.All_Ge_0.All_In_Icc.All_Gt0Deriv2.ContinuousOn_Icc)
* [Hyperreal](../?lemma=Hyperreal) 非标准分析
* [Complex](../?lemma=Complex) 复分析，例：
  - [复数域一元四次方程完全根式解](md/arxiv/quartic_equation/复数域一元四次方程完全根式解.md)
  - [常系数齐次线性递推通项公式](../?lemma=Complex.Any_All_Eq_Dot_MulDescFactorial.of.All_Eq_Dot)
  - [梅森定律](../?lemma=Complex.Eq_Mul_SqrtDiv.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.All_Eq_MulMul_Sin_Cos)
  - [悬链线](../?lemma=Complex.Any_Eq_AddMul_CoshDivSub.of.All_EqDeriv_Mul_ExpMulIArctanDeriv.ContDiff_2.Differentiable)
* [Set](../?lemma=Set) 集合论
* [Finset](../?lemma=Finset) 有限集合论，例：
  - [k-means 聚类](../?lemma=Finset.LtAddSumS_SquareSub_DivSum.of.LtAbsSSub_DivSum.NotIn.In.GtCard_0)
* [List](../?lemma=List) 列表理论
* [Vector](../?lemma=Vector) 向量（一维张量）理论
* [Matrix](../?lemma=Matrix) 矩阵理论，例：
  - [置盐定理](../?lemma=Matrix.Any_And_EqSMul_VecMul_UpdateCol.of.IsIrreducibleUpdateColAdd_Dot.LtDot_Add_SMul.EqSMul.All_Gt_0)
  - [Cholesky 分解](../?lemma=Matrix.Eq_Mul_Adjoint.of.All_Eq_Ite__Ite_Sqrt_0.All_Lt0Dot_MulVec.EqAdjoint), [PLU 分解](../?lemma=Matrix.EqMul_T_1.IsLowerTriangular.IsUpperTriangular.EqMulS)
  - [旋转位置编码 RoPE 的 恒等式验证](md/arxiv/rope/旋转位置编码RoPE的Lean4恒等式验证.md)
  - [滑动窗口下KV-Cache正确性验证](md/arxiv/kv_cache/滑动窗口下KV-Cache正确性验证.md)
* [Tensor](../?lemma=Tensor) 形式化张量演算，语义上与 **torch.Tensor** 对齐，用于深度学习算法的形式化表述与验证
  - [Hugging Face Transformers 模型相关 arXiv 论文解读](md/arxiv/myhz0606/)
* [Random](../?lemma=Random) 概率论与随机过程，例：
  - [独立高斯之和](../?lemma=Random.Distributed_GaussianRealSumS.All_Distributed_GaussianReal_SquareGet.All_IndepGetS)、[𝒳²(n)](../?lemma=Random.DistributedSum_Square_ChiSquare.All_Distributed_GaussianReal01.All_IndepGetS)、[Fisher](../?lemma=Random.Distributed_FisherReal_Mul_Sub_1.All_And_Distributed_GaussianReal_Square.Gt_1.Gt_1)、[弱大数定律](../?lemma=Random.EqLim_Prob_BraceLtAbsSubDivSum_Get.All_EqVar_Get.All_EqExpect_Get.All_IndepGetS.All_MemLp_2Pi.All_PSpacePiGet)、[克拉默](../?lemma=Random.SatisfiesLDP_EmpiricalMeanLawPi_CramerRateFromSanov.of.All_BddAbove.HasFiniteMGF)
  - [朴素贝叶斯文档分类](../?lemma=Random.ArgMax_Prob_CondGetS.eq.ArgMax_Mul_Prod_Prob_CondGetS.All_FunctionLt0_Function_CondIndepGetS)
  - [Markov 模型：从 CRF 到 PPO](md/arxiv/ppo/Markov模型的Lean4描述：从CRF到PPO.md)

-------

**给思考加上发动机**：把算法性质写成命题，再一步一步证明。库中已有的引理可以检索并复用，同一段论证不必反复手写。每份证明留在编辑器里，注释、Lean 源码与 LaTeX 并排呈现。

本库是一部可检索的 Lean 4 参考，面向学生与研究者、从事算法设计与分析的人，以及在课堂或自学中阅读形式化证明的读者。
