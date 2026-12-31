项目工件：<https://github.com/math-proof/lemma>

定义：[旋转矩阵](?lemma=Matrix.Rotary.eq.VstackHstackSSMulS_1)，相对：[softmax](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main)，三维 RoPE：[对半布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary3d) 与 [交错布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary%273d)，配对：[内积](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub)，布局：[共轭](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary)，实现：[kernel](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend)，加法：[群律](?lemma=Real.Mul_Rotary.eq.RotaryAdd)，正交：[单位阵](?lemma=Matrix.MulT_Rotary.eq.Eye)

# 摘要

旋转位置编码（RoPE）用二维平面上的旋转把 token 下标写进 query 与 key。使其有用的恒等式——kernel 求值、正交、角度相加、以及注意力化到相对偏移——本身是标准的，但通常只对 \(2\times 2\) 块或固定几何频率写出，且未经机器检验。

我们在 `lemma` 库中用 Lean 4 展开一维、二维与三维 RoPE。对任意角向量 \(\alpha\in\mathbb{R}^{d}\)（此处 \(d\) 已是半维）定义两个矩阵 \(\mathrm{R}(\alpha),\mathrm{R}'(\alpha)\in\mathbb{R}^{(d+d)\times(d+d)}\)。不带撇的是 Hugging Face Transformers 的奇偶对半布局[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md)；带撇的是苏剑林等原文的交错块对角布局[[1]](https://arxiv.org/abs/2104.09864)。二者被固定的奇偶聚集 \(\boldsymbol{P}\) 共轭：\(\mathrm{R}'(\alpha)=\boldsymbol{P}^{\top}\mathrm{R}(\alpha)\boldsymbol{P}\)，且逐元 \(\mathrm{R}'(\alpha)_{i,j}=\mathrm{R}(\alpha)_{i^{\mathrm{toSplit}},j^{\mathrm{toSplit}}}\)。

我们给出如下机器检验结果：实现公式 \(\mathrm{R}(\alpha)\,x=x\odot\cos(\alpha\mathbin{+\mkern-4mu+}\alpha)+((-x_{1})\mathbin{+\mkern-4mu+}x_{0})\odot\sin(\alpha\mathbin{+\mkern-4mu+}\alpha)\)；正交 \(\mathrm{R}(\alpha)^{\top}\mathrm{R}(\alpha)=I_{d+d}\) 与 \(\mathrm{R}(-\alpha)=\mathrm{R}(\alpha)^{\top}\)；自由角群律 \(\mathrm{R}(\alpha)\mathrm{R}(\beta)=\mathrm{R}(\alpha+\beta)\)；RoFormer 配对 \((\mathrm{R}(\alpha)\,q)^{\top}(\mathrm{R}(\beta)\,k)=q^{\top}\mathrm{R}(\beta-\alpha)\,k\)；撇号布局上同样的转置积 \(\mathrm{R}'(\alpha)^{\top}\mathrm{R}'(\beta)=\mathrm{R}'(\beta-\alpha)\)；以及在线性假设 \(\theta_{i}=i\,\tau\) 下，softmax 注意力的相对形式——每个未归一化权重只依赖 \(\mathrm{R}(\theta_{k}-\theta_{i})\)，并可改写为 \(\mathrm{R}(\theta_{k-i})\) 或 \(\mathrm{R}(\theta_{i-k})^{\top}\)。交互陈述见 [lemma.cn](http://www.lemma.cn/)。

# 1 引言

Transformer 需要次序的表示[[4]](https://arxiv.org/abs/1706.03762)。旋转位置编码（RoPE）[[1]](https://arxiv.org/abs/2104.09864)[[2]](https://www.sciencedirect.com/science/article/pii/S0925231223011861) 对 query、key 的每一对通道，按依赖 token 下标的角度旋转。它现已是开源语言模型的默认位置偏置[[5]](https://arxiv.org/abs/2302.13971)。代数内容是古典的：平面旋转构成 \(\mathrm{SO}(2)\) 的交换子群，转置即逆，乘积加角。RoFormer 记下对注意力有用的推论

\[
\bigl(\mathrm{R}_{\Theta,m}\,q\bigr)^{\top}\bigl(\mathrm{R}_{\Theta,n}\,k\bigr)
= q^{\top} \mathrm{R}_{\Theta,n-m}\,k,
\]

并把相对矩阵写成转置积 \(\mathrm{R}_{\Theta,n-m}=(\mathrm{R}_{\Theta,m})^{\top}\mathrm{R}_{\Theta,n}\)。该式在 Lean 4 中由矩阵版 [Matrix.DotMulSRotary.eq.Dot_MulRotarySub](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub) 机器检验；证明见 §8.1。后来的综述把 \(2\times 2\) 规则单独写出：\(\rho(\theta)^{\top}=\rho(-\theta)\)、\(\rho(\theta)\rho(\theta')=\rho(\theta+\theta')\)[[8]](https://arxiv.org/abs/2410.06205)。

这些恒等式在单个平面上用手算很容易，再经块对角直和抬上去。实现真正去乘的布局则不那么顺手：嵌入拆成前半与后半，平面 \(p\) 混合的是坐标 \(p\) 与 \(p+d\)，而非 \(2p\) 与 \(2p+1\)。高效求值

\[
\mathrm{R}(\alpha)\,x
= x \odot \cos(\alpha\mathbin{+\mkern-4mu+}\alpha)
+ \mathrm{rotateHalf}(x)\odot\sin(\alpha\mathbin{+\mkern-4mu+}\alpha)
\]

出现在 Hugging Face kernel[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md)[[5]](https://arxiv.org/abs/2302.13971) 中，并不是上面配对式所写的交错矩阵。RoFormer 矩阵与 kernel 公式之间的缝，正适合机器检验。

本文在 Lean 4[[12]](https://link.springer.com/chapter/10.1007/978-3-030-79876-5_37) 上、在形状为自然数列表、矩阵乘为带类型 `Dot` 实例的 `lemma` 张量库中记录这一发展。对象是两个自由角向量上的映射

\[
\mathrm{R},\;\mathrm{R}' : \mathbb{R}^{d} \to \mathbb{R}^{(d+d)\times(d+d)}：
\]

`rotaryMatrix` 是 Hugging Face 对半矩阵，`rotaryMatrix'` 是苏剑林等的原文交错矩阵。\(\mathrm{R}\) 不内建任何频率表。几何 RoPE 角 \(\theta_{i,p}=\lambda\,i/b^{p/d}\) 只在后文出现，且只作为常频率向量 \(\tau\in\mathbb{R}^{d}\) 的特例 \(\theta_{i}=i\,\tau\)。相对下标所需的算术仅此；YaRN 式缩放及其他学得或插值频率[[9]](https://arxiv.org/abs/2309.00071) 是同一条引理换一个 \(\tau\)。

**贡献。** 下列一维、二维与三维 RoPE 事实均经机器检验。每个公开名是库中的模块路径；路径即陈述。

1. **两种布局。** [Matrix.Rotary.eq.VstackHstackSSMulS_1](?lemma=Matrix.Rotary.eq.VstackHstackSSMulS_1) 是 Hugging Face 的 `rotate_half`；[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary) 是 RoFormer 矩阵。二者被奇偶聚集 \(\boldsymbol{P}=\mathrm{interleave}\,d\) 共轭：[Matrix.Rotary%27.eq.MulMul_Rotary](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary) 陈述 \(\mathrm{R}'(\alpha)=\boldsymbol{P}^{\top}\mathrm{R}(\alpha)\boldsymbol{P}\)，[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary) 陈述逐元形式。
2. **实现。** [Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend)：Hugging Face 矩阵上的 kernel 公式。
3. **正交。** [Matrix.MulT_Rotary.eq.Eye](?lemma=Matrix.MulT_Rotary.eq.Eye)：\(\mathrm{R}(\alpha)^{\top}\mathrm{R}(\alpha)=I_{d+d}\)，以及 \(\mathrm{R}(-\alpha)=\mathrm{R}(\alpha)^{\top}\) 与 \(\mathrm{R}(-\alpha)\mathrm{R}(\alpha)=I_{d+d}\)。
4. **可加。** [Real.Mul_Rotary.eq.RotaryAdd](?lemma=Real.Mul_Rotary.eq.RotaryAdd)：\(\mathrm{R}(\alpha)\mathrm{R}(\beta)=\mathrm{R}(\alpha+\beta)\)，对任意角向量，不限于整数 token 下标。
5. **配对。** [DotMulSRotary.eq.Dot_MulRotarySub](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub)：自由角上的 RoFormer 配对（矩阵版）。RoFormer 布局上同样的转置积是 [Matrix.MulT_Rotary%27.eq.Rotary%27Sub](?lemma=Matrix.MulT_Rotary%27.eq.Rotary%27Sub)：\(\mathrm{R}'(\alpha)^{\top}\mathrm{R}'(\beta)=\mathrm{R}'(\beta-\alpha)\)。
6. **相对注意力。** [Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main)：对每个 query、key 作用 \(\mathrm{R}(\theta_{i})\) 后，未归一化权重依赖 \(\mathrm{R}(\theta_{k}-\theta_{i})\)；在 \(\theta_{i}=i\,\tau\) 下该矩阵为 \(\mathrm{R}(\theta_{k-i})\) 或 \(\mathrm{R}(\theta_{i-k})^{\top}\)。
7. **二维网格。** 同一模块还证明了两种布局上的网格版本（定理 8.5）：位于第 \(r_{i}\) 行、第 \(c_{i}\) 列的 token 由两轴频率表拼成的块旋转作用，两 token 之间的权重只依赖行差与列差。
8. **三维网格。** 定理 8.6 将两种布局的相对位置公式推广到三轴坐标。固定 query 和 key 后，旋转对打分的影响只取决于三个坐标差。

数学并不新。这里打包的是一对形式对象——RoFormer 矩阵与 Hugging Face 矩阵——二者之间已检验的共轭、不强于下标线性的频率假设，以及从 Hugging Face 定义到 softmax 恒等式的完整链条。

# 2 相关工作

RoFormer[[1]](https://arxiv.org/abs/2104.09864)[[2]](https://www.sciencedirect.com/science/article/pii/S0925231223011861) 引入 RoPE，在交错对 \((2p,\,2p+1)\) 上写出 \(2\times 2\) 旋转的块对角矩阵，并导出配对式。文中强调正交与内积的相对偏移形式。相对矩阵写成转置积 \(\mathrm{R}_{\Theta,n-m}=(\mathrm{R}_{\Theta,m})^{\top}\mathrm{R}_{\Theta,n}\)，而非自由角复合 \(\mathrm{R}(\alpha)\mathrm{R}(\beta)=\mathrm{R}(\alpha+\beta)\)。Hugging Face Transformers 使用共轭的对半布局，并以 `rotate_half` 求值[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md)。两篇公开矩阵即下文（HF）与（Su）；本文对二者及共轭作机器检验。

加法律在后来的理论工作中已写出。Liu 等[[6]](https://arxiv.org/abs/2504.06308) 称之为指数可加性：若 \(XY=YX\)，则 \(\exp(X)\exp(Y)=\exp(X+Y)\)。在 Lie 参数 \(\mathrm{R}_{\boldsymbol{x}}=\exp(\sum_{i}x_{i}B_{i})\) 与交换生成元下，这正是 \(\mathrm{R}_{\boldsymbol{u}}\mathrm{R}_{\boldsymbol{v}}=\mathrm{R}_{\boldsymbol{u}+\boldsymbol{v}}\)，他们并记下 \(\mathrm{R}_{\boldsymbol{u}}^{\top}\mathrm{R}_{\boldsymbol{v}}=\mathrm{R}_{\boldsymbol{v}-\boldsymbol{u}}\)。Zhang 等[[7]](https://arxiv.org/abs/2512.07805) 写成单参数子群律 \(\mathbf{G}(n+m)=\mathbf{G}(n)\mathbf{G}(m)\)，把 RoPE 收为乘性 GRAPE。Barbero 等[[8]](https://arxiv.org/abs/2410.06205) 用整数特例 \(\rho(g)^{i}=\rho(ig)\)，故 \(\mathrm{R}^{i}\mathrm{R}^{j}=\mathrm{R}^{i+j}\)。YaRN 等上下文扩展[[9]](https://arxiv.org/abs/2309.00071) 保留此群律，只改频率。本文不把加法律当作新数学；只对 Hugging Face 矩阵与任意一对角向量作机器检验，并把转置积运到 RoFormer 矩阵。实现笔记[[5]](https://arxiv.org/abs/2302.13971)[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md) 经 kernel 公式求值，而非稠密的 \((d+d)\times(d+d)\) 乘法。

更广的相对注意力包括 Shaw 等[[10]](https://aclanthology.org/N18-2074/) 与 ALiBi[[11]](https://arxiv.org/abs/2108.12409)。我们不比较方法，只认证旋转这一特例的代数。

形式化一侧，mathlib[[13]](https://dl.acm.org/doi/10.1145/3372885.3373824)[[14]](https://leanprover-community.github.io/mathlib4_docs/) 含我们实数与向量引理底下的三角加法公式，但没有 RoPE 矩阵或注意力恒等式。

# 3 张量与记号

环境类型是以 \(s:\mathrm{List}\,\mathbb{N}\) 为形状的实张量。长 \(d\) 的向量形状为 \([d]\)；\((d+d)\times(d+d)\) 矩阵形状为 \([d+d,\,d+d]\)。加减乘、余弦正弦皆逐点。矩阵乘写作 \(A @ B\)，是 `Dot` 类的实例，结果形状为 `matmul_shape`。两个 \(1\)-张量的内积仍写作 `@`；库把该标量包成形状为 `[]` 的实张量。正交即 \(A^{\top} @ A = I\)。

全文 Lean 参数 \(d\) 是*半*维：嵌入宽为 \(d+d\)。这与奇偶（对半）配对一致，并避开宽度为偶数的旁条件。\(1\)-张量拼接记 \(\mathbin{+\mkern-4mu+}\)，逐点积记 \(\odot\)。下标 \(\theta[i]\) 是沿首轴的 `GetElem`。对 \(k,t:\mathrm{Fin}\,n\) 且 \(k\ge t\)，差 \(k-t\) 与值的减法一致（[Nat.ValSub.eq.SubValS.of.Ge](?lemma=Nat.ValSub.eq.SubValS.of.Ge)）。

\(\mathrm{R}(\alpha)\) 为 Lean 函数 `rotaryMatrix`（Hugging Face），\(\mathrm{R}'(\alpha)\) 为 `rotaryMatrix'`（RoFormer）。奇偶聚集为 \(\boldsymbol{P}=\mathrm{interleave}\,d\)。

# 4 旋转矩阵

库对同一角向量 \(\alpha\in\mathbb{R}^{d}\) 定义两个旋转矩阵，差别只在哪些坐标构成一个平面。下列阵列即相应引理 docstring 中的 LaTeX；二者都把公开矩阵写成 \({\boldsymbol{R}}^{d}_{\Theta,m}\)，而 Lean 的 \(d\) 是半维，故 \(\alpha\) 扮演 \((m\theta_{1},\ldots,m\theta_{d/2})\)，矩阵形状为 \([d+d,\,d+d]\)。

## 4.1 Hugging Face 对半矩阵

**定义 4.1**（对半旋转矩阵）。设 \(\alpha\in\mathbb{R}^{d}\)，\(I_{d}\) 为 \(d\times d\) 单位阵。定义

\[
\mathrm{R}(\alpha)
=
\begin{pmatrix}
I_{d} \odot \cos\alpha & -(I_{d} \odot \sin\alpha) \\
I_{d} \odot \sin\alpha & \phantom{-}I_{d} \odot \cos\alpha
\end{pmatrix}
\in \mathbb{R}^{(d+d)\times(d+d)},
\]

其中 \(\odot\) 把向量 \(\cos\alpha\)（或 \(\sin\alpha\)）广播到各块的对角。库中这是两行水平拼接再竖直拼接。技术上，本定义的 Lean 陈述即 [Matrix.Rotary.eq.VstackHstackSSMulS_1](?lemma=Matrix.Rotary.eq.VstackHstackSSMulS_1)。

这是 Hugging Face Transformers 的奇偶布局[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md)：平面 \(p\) 为对 \((p,\,p+d)\)，与 `rotate_half` 一致。引理 docstring 把同一矩阵写成公开的展开式

\[
{\boldsymbol{R}}^{d}_{\Theta,m}=\begin{pmatrix}
\cos m\theta_{1} & 0 & \cdots & 0 & -\sin m\theta_{1} & 0 & \cdots & 0 \\
0 & \cos m\theta_{2} & \cdots & 0 & 0 & -\sin m\theta_{2} & \cdots & 0 \\
\vdots & \vdots & \ddots & \vdots & \vdots & \vdots & \ddots & \vdots \\
0 & 0 & \cdots & \cos m\theta_{d/2} & 0 & 0 & \cdots & -\sin m\theta_{d/2} \\
\sin m\theta_{1} & 0 & \cdots & 0 & \cos m\theta_{1} & 0 & \cdots & 0 \\
0 & \sin m\theta_{2} & \cdots & 0 & 0 & \cos m\theta_{2} & \cdots & 0 \\
\vdots & \vdots & \ddots & \vdots & \vdots & \vdots & \ddots & \vdots \\
0 & 0 & \cdots & \sin m\theta_{d/2} & 0 & 0 & \cdots & \cos m\theta_{d/2}
\end{pmatrix}.
\]

块形式即此展开式。作用于对半向量 \(x=x_{0}\mathbin{+\mkern-4mu+}x_{1}\)（\(x_{0},x_{1}\in\mathbb{R}^{d}\)）时，定义为同时的平面旋转

\[
\begin{pmatrix} y_{0,p} \\ y_{1,p} \end{pmatrix}
=
\begin{pmatrix}
\cos\alpha_{p} & -\sin\alpha_{p} \\
\sin\alpha_{p} & \phantom{-}\cos\alpha_{p}
\end{pmatrix}
\begin{pmatrix} x_{0,p} \\ x_{1,p} \end{pmatrix}.
\]

## 4.2 RoFormer 交错矩阵

**定义 4.2**（交错旋转矩阵，[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary)）。苏剑林等原文[[1]](https://arxiv.org/abs/2104.09864) 的旋转矩阵作用在交错对 \((2p,\,2p+1)\)（一基下标 \((2i-1,\,2i)\)）。引理 docstring 记下

\[
{\boldsymbol{R}}^{d}_{\Theta,m}=\begin{pmatrix}
\cos m\theta_{1} & -\sin m\theta_{1} & 0 & 0 & \cdots & 0 & 0 \\
\sin m\theta_{1} & \cos m\theta_{1} & 0 & 0 & \cdots & 0 & 0 \\
0 & 0 & \cos m\theta_{2} & -\sin m\theta_{2} & \cdots & 0 & 0 \\
0 & 0 & \sin m\theta_{2} & \cos m\theta_{2} & \cdots & 0 & 0 \\
\vdots & \vdots & \vdots & \vdots & \ddots & \vdots & \vdots \\
0 & 0 & 0 & 0 & \cdots & \cos m\theta_{d/2} & -\sin m\theta_{d/2} \\
0 & 0 & 0 & 0 & \cdots & \sin m\theta_{d/2} & \cos m\theta_{d/2}
\end{pmatrix}.
\]

我们把此矩阵记为 \(\mathrm{R}'(\alpha)\)。偶数行 \(i=2p\) 上非零元是对角的 \(\cos\alpha_{p}\) 与右侧紧邻的 \(-\sin\alpha_{p}\)；下一行是左侧紧邻的 \(\sin\alpha_{p}\) 与对角的 \(\cos\alpha_{p}\)（[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary)）。

## 4.3 对照

两种布局只差一个与 \(\alpha\) 无关的固定奇偶聚集。

**定义 4.3**（奇偶聚集，[Matrix.Interleave.eq.KroneckerDelta_ToSplit](?lemma=Matrix.Interleave.eq.KroneckerDelta_ToSplit)）。令 \(\boldsymbol{P}:=\mathrm{interleave}\,d\in\mathbb{R}^{(d+d)\times(d+d)}\) 为引理 docstring 中的置换阵

\[
{\boldsymbol{P}}=\begin{pmatrix}
1 & 0 & 0 & 0 & \cdots & 0 & 0 \\
0 & 0 & 1 & 0 & \cdots & 0 & 0 \\
\vdots & \vdots & \vdots & \vdots & \ddots & \vdots & \vdots \\
0 & 0 & 0 & 0 & \cdots & 1 & 0 \\
0 & 1 & 0 & 0 & \cdots & 0 & 0 \\
0 & 0 & 0 & 1 & \cdots & 0 & 0 \\
\vdots & \vdots & \vdots & \vdots & \ddots & \vdots & \vdots \\
0 & 0 & 0 & 0 & \cdots & 0 & 1
\end{pmatrix},
\]

于是 \((\boldsymbol{P}x)_{i}=x_{2i}\)、\((\boldsymbol{P}x)_{i+d}=x_{2i+1}\)。

\(\boldsymbol{P}\) 正交：\(\boldsymbol{P}^{\top}@\boldsymbol{P}=I_{d+d}\)（[Matrix.MulT_Interleave.eq.Eye](?lemma=Matrix.MulT_Interleave.eq.Eye)），且 \(\boldsymbol{P}@\boldsymbol{P}^{\top}=I_{d+d}\)（[Matrix.Mul_InterleaveT.eq.Eye](?lemma=Matrix.Mul_InterleaveT.eq.Eye)）。
其行列式也已形式化为
\(\det(\boldsymbol{P})=(-1)^{d/2}\)
（[DetInterleave.eq.PowNeg1Div_2](?lemma=Matrix.DetInterleave.eq.PowNeg1Div_2)），刻画了该奇偶聚集置换的奇偶性。

**定理 4.4**（共轭，[Matrix.Rotary%27.eq.MulMul_Rotary](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary)）。对每一 \(\alpha\in\mathbb{R}^{d}\)，

\[
\mathrm{R}'(\alpha)
=
\bigl((\mathrm{interleave}\,d)^{\top} @ \mathrm{R}(\alpha)\bigr) @ \mathrm{interleave}\,d.
\]

故 \(\mathrm{R}'(\alpha)=\boldsymbol{P}^{\top}\mathrm{R}(\alpha)\boldsymbol{P}\)：交错向量先被聚到对半布局，经 Hugging Face 矩阵旋转，再散射回去。展开式的四个象限变成交错矩阵的 \(2\times 2\) 块。

逐元则是坐标重标号。

**引理 4.5**（[Fin.ToSplit.eq.Ite_Div_2](?lemma=Fin.ToSplit.eq.Ite_Div_2)）。对 \(i:\mathrm{Fin}\,(d+d)\)，

\[
i^{\mathrm{toSplit}}
=
\begin{cases}
i/2 & \text{\(i\) 为偶},\\
i/2+d & \text{\(i\) 为奇}.
\end{cases}
\]

交错的偶数下落在前半，奇数下落在后半。

**定理 4.6**（逐元对照，[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary)）。对每一 \(\alpha\in\mathbb{R}^{d}\) 与 \(i,j:\mathrm{Fin}\,(d+d)\)，

\[
\mathrm{R}'(\alpha)_{i,j}
=
\mathrm{R}(\alpha)_{i^{\mathrm{toSplit}},\,j^{\mathrm{toSplit}}}.
\]

四个象限对应四条象限引理：[MulCos_Delta.of.Lt.Lt](?lemma=Matrix.Rotary.eq.MulCos__KroneckerDelta.of.Lt.Lt)、[MulCos_Delta.of.Ge.Ge](?lemma=Matrix.Rotary.eq.MulCos_Sub__KroneckerDelta.of.Le.Le)、[MulSin_Delta.of.Ge.Lt](?lemma=Matrix.Rotary.eq.MulSin__KroneckerDeltaSub.of.Lt.Le)、[MulNegSin_Delta.of.Lt.Ge](?lemma=Matrix.Rotary.eq.MulNegSin_Sub__KroneckerDelta.of.Le.Lt)。

Kernel 实现（§5）是关于 \(\mathrm{R}\) 的陈述，因为那是 `rotate_half` 实现的布局。§8.1 的配对链对 \(\mathrm{R}\) 写出；\(\mathrm{R}'\) 上匹配的矩阵恒等式是定理 7.2。

# 5 实现公式

稠密地乘对半矩阵并不是 Hugging Face RoPE 的跑法。Kernel 形式只要一份余弦、一份正弦，再加一次半交换。

**定理 5.1**（实现，[Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend)）。设 \(\alpha\in\mathbb{R}^{d}\)、\(x\in\mathbb{R}^{d+d}\)，并写

\[
x_{0}:=x_{[:d]},\qquad
x_{1}:=x_{[d:]},
\]

为其两半。Lean 陈述使用异构乘法与加法：操作数长度可以不同，运算内部把它们缩放到最大长度；一旦两个切片长度都归结为 \(d\)，结果长度即为 \(d+d\)，陈述中的异构等号也就成为普通等号。则

\[
\mathrm{R}(\alpha)\,@\,x
=
x \odot \bigl(\cos(\alpha\mathbin{+\mkern-4mu+}\alpha)\bigr)
+
\bigl((-x_{1})\mathbin{+\mkern-4mu+}x_{0}\bigr) \odot \bigl(\sin(\alpha\mathbin{+\mkern-4mu+}\alpha)\bigr).
\]

证明先认出 \(x=x_{0}\mathbin{+\mkern-4mu+}x_{1}\)；沿 [List.ConsLengthSlice.eq.List](?lemma=List.ConsLengthSlice.eq.List) 的 cast 仍出现在证明内部，用于识别两个 slice append。随后套用已拆开的恒等式 [Matrix.MulRotary_Append.eq.AddMulSAppend](?lemma=Matrix.MulRotary_Append.eq.AddMulSAppend)：展开定义 4.1，四块乘 \(x_{0}\mathbin{+\mkern-4mu+}x_{1}\)，再拼回。\((-x_{1})\mathbin{+\mkern-4mu+}x_{0}\) 正是 Hugging Face 的 `rotate_half`[[3]](https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md)。定理 5.1 因此证明 kernel 与 Hugging Face 矩阵是同一映射。交错矩阵 \(\mathrm{R}'\) 随后由定理 4.4 恢复。

交错布局的 kernel 完全类似：对半复制变为逐对复制，`rotate_half` 变为逐对交换取反 \(J\)（[Matrix.MulVecRotary%27.eq.Stack_IteEqMod_20_AddMulSGet](?lemma=Matrix.MulVecRotary%27.eq.Stack_IteEqMod_20_AddMulSGet)）。

# 6 正交性

每一对坐标 \((x_{0,p},x_{1,p})\) 被标准 \(2\times 2\) 矩阵

\[
\rho(\alpha_{p})
=
\begin{pmatrix}
\cos\alpha_{p} & -\sin\alpha_{p} \\
\sin\alpha_{p} & \phantom{-}\cos\alpha_{p}
\end{pmatrix}
\]

旋转。它属于 \(\mathrm{SO}(2)\)：保欧氏长度的保向平面线性映射，等价于 \(\{A\in\mathbb{R}^{2\times 2}:A^{\top}A=I_{2},\;\det A=1\}\)。对半矩阵 \(\mathrm{R}(\alpha)\) 在每一平面 \(p\) 独立作用一个 \(\rho(\alpha_{p})\)，故 \(\mathrm{R}(\alpha)\) 自身落在 \(\mathrm{SO}(d+d)\)。

**引理 6.1**（[Matrix.RotaryNeg.eq.TRotary](?lemma=Matrix.RotaryNeg.eq.TRotary)）。对每一 \(\alpha\in\mathbb{R}^{d}\)，\(\mathrm{R}(-\alpha)=\mathrm{R}(\alpha)^{\top}\)。

证明是奇偶恒等式 \(\cos(-\alpha)=\cos\alpha\)、\(\sin(-\alpha)=-\sin\alpha\)，以及 \(2\times 2\) 水平拼接堆的块转置（[Matrix.TVstackHstackS.eq.VstackHstackS_T](?lemma=Matrix.TVstackHstackS.eq.VstackHstackS_T)）。

**引理 6.2**（[Matrix.EqRotary01](?lemma=Matrix.EqRotary01)）。\(\mathrm{R}(0)=I_{d+d}\)。RoFormer 布局同一条：[Matrix.EqRotary%2701](?lemma=Matrix.EqRotary%2701) 陈述 \(\mathrm{R}'(0)=I_{d+d}\)。

这是 \(\cos 0=1\)、\(\sin 0=0\) 与块恒等式 [Matrix.EqVstackHstackS](?lemma=Matrix.EqVstackHstackS)。

**定理 6.3**（正交，[Matrix.MulT_Rotary.eq.Eye](?lemma=Matrix.MulT_Rotary.eq.Eye)）。对每一 \(\alpha\in\mathbb{R}^{d}\)，

\[
\mathrm{R}(\alpha)^{\top} @ \mathrm{R}(\alpha) = I_{d+d}.
\]

由 §7 的差恒等式得 \(\mathrm{R}(\alpha)^{\top}@\mathrm{R}(\alpha)=\mathrm{R}(\alpha-\alpha)=\mathrm{R}(0)\)，再套引理 6.2。结合引理 6.1 得另一侧左逆（[Real.EqMulRotaryS_1](?lemma=Real.EqMulRotaryS_1)）：\(\mathrm{R}(-\alpha)\,@\,\mathrm{R}(\alpha)=I_{d+d}\)。

**交错布局。** 三条恒等式均直接迁移到 \(\mathrm{R}'\)：\(\mathrm{R}'(-\alpha)=\mathrm{R}'(\alpha)^{\top}\)（[Matrix.Rotary%27Neg.eq.TRotary%27](?lemma=Matrix.Rotary%27Neg.eq.TRotary%27)），\(\mathrm{R}'(0)=I_{d+d}\)（[Matrix.EqRotary%2701](?lemma=Matrix.EqRotary%2701)），\(\mathrm{R}'(\alpha)^{\top}@\mathrm{R}'(\alpha)=I_{d+d}\)（[Matrix.MulT_Rotary%27.eq.Eye](?lemma=Matrix.MulT_Rotary%27.eq.Eye)）。

# 7 可加性

**定理 7.1**（转置积，[Matrix.MulT_Rotary.eq.RotarySub](?lemma=Matrix.MulT_Rotary.eq.RotarySub)）。对所有 \(\alpha,\beta\in\mathbb{R}^{d}\)，

\[
\mathrm{R}(\alpha)^{\top} @ \mathrm{R}(\beta) = \mathrm{R}(\beta-\alpha).
\]

这是 RoFormer 对 \(\mathrm{R}_{\Theta,n-m}\) 的定义在自由角、Hugging Face 矩阵上的形式。证明展开定义 4.1 两侧，乘四乘四的块型（[Matrix.MulVstackS_Hstack.eq.VstackHstackSAddS_Mul](?lemma=Matrix.MulVstackS_Hstack.eq.VstackHstackSAddS_Mul)、[Matrix.MulSMulS_1.eq.SMulMul__1](?lemma=Matrix.MulSMulS_1.eq.SMulMul__1)），并套张量余弦、正弦减法

\[
\begin{align*}
\cos(\beta-\alpha)&=\cos\alpha\odot\cos\beta+\sin\alpha\odot\sin\beta,\\
\sin(\beta-\alpha)&=\sin\beta\odot\cos\alpha-\cos\beta\odot\sin\alpha,
\end{align*}
\]

RoFormer 矩阵由共轭满足同一律。

**定理 7.2**（[Matrix.MulT_Rotary%27.eq.Rotary%27Sub](?lemma=Matrix.MulT_Rotary%27.eq.Rotary%27Sub)）。对所有 \(\alpha,\beta\in\mathbb{R}^{d}\)，

\[
\mathrm{R}'(\alpha)^{\top} @ \mathrm{R}'(\beta) = \mathrm{R}'(\beta-\alpha).
\]

证明写 \(\mathrm{R}'(\alpha)=\boldsymbol{P}^{\top}\mathrm{R}(\alpha)\boldsymbol{P}\)（定理 4.4），消去 \(\boldsymbol{P}^{\top}@\boldsymbol{P}=I\) 与 \(\boldsymbol{P}@\boldsymbol{P}^{\top}=I\)，再套定理 7.1。

**定理 7.3**（加法群律，[Real.Mul_Rotary.eq.RotaryAdd](?lemma=Real.Mul_Rotary.eq.RotaryAdd)）。对所有 \(\alpha,\beta\in\mathbb{R}^{d}\)，

\[
\mathrm{R}(\alpha)\,@\,\mathrm{R}(\beta) = \mathrm{R}(\alpha+\beta).
\]

把 \(\alpha+\beta=\beta-(-\alpha)\)（`add_comm`，[Int.Add.eq.Sub_Neg](?lemma=Int.Add.eq.Sub_Neg)）与 \(\alpha=-(-\alpha)\) 代入。引理 6.1 给出 \(\mathrm{R}(\alpha)=\mathrm{R}(-\alpha)^{\top}\)。定理 7.1 再得 \(\mathrm{R}(-\alpha)^{\top}@\mathrm{R}(\beta)=\mathrm{R}(\beta-(-\alpha))\)。

这是 Liu 等[[6]](https://arxiv.org/abs/2504.06308) 与 Zhang 等[[7]](https://arxiv.org/abs/2512.07805) 已陈述的可加性在对半、自由角上的形式。此处对完整对半矩阵与任意一对角向量成立：没有 token 下标，也没有几何频率表。特例 \(\beta=\alpha\) 经 \(\mathrm{R}(0)=I\) 回到定理 6.3。

把定理 7.1 与 \(\theta\) 对下标的线性合成，得到按 token 下标的形式。

**命题 7.4**（[DotT.eq.RotaryMatrixGet_Sub.of.Eq_Stack_Mul.Ge](?lemma=Matrix.MulT_RotaryGet.eq.RotaryGet_Sub.of.Eq_Stack_SMul.Ge)）。设 \(\theta\in\mathbb{R}^{n\times d}\) 满足 \(\theta_{i}=i\,\tau\)（固定 \(\tau\in\mathbb{R}^{d}\)），且 \(k,t:\mathrm{Fin}\,n\)、\(k\ge t\)。则

\[
\mathrm{R}(\theta_{t})^{\top} @ \mathrm{R}(\theta_{k}) = \mathrm{R}(\theta_{k-t}).
\]

RoFormer 布局上同一算术（以固定 \(\tau\) 的偏移量 \(t\le k\) 表述）为 [Real.MulT_Rotary%27SMul.eq.Rotary%27SMulSub.Le](?lemma=Real.MulT_Rotary%27SMul.eq.Rotary%27SMulSub.Le)：\((\mathrm{R}'(t\tau))^{\top}@\mathrm{R}'(k\tau)=\mathrm{R}'((k-t)\tau)\)。

定理 7.1 之外唯一的算术是 \(\theta_{k}-\theta_{t}=\theta_{k-t}\)（[Matrix.Sub_Get.eq.Get_Sub.of.Eq_Stack_SMul.Ge](?lemma=Matrix.Sub_Get.eq.Get_Sub.of.Eq_Stack_SMul.Ge)），即一旦把 \(k-t\) 读成值而非回绕，便是 \((k-t)\tau\)（[Nat.CoeSub.eq.SubCoeS.of.Ge](?lemma=Nat.CoeSub.eq.SubCoeS.of.Ge)）。

# 8 注意力中的相对位置

## 8.1 两个旋转向量的配对

RoFormer 的相对位置律是内积恒等式

\[
\bigl(\mathrm{R}_{\Theta,m}\,q\bigr)^{\top}\bigl(\mathrm{R}_{\Theta,n}\,k\bigr)
= q^{\top} \mathrm{R}_{\Theta,n-m}\,k.
\]

库对自由角向量证明此事，无频率假设。两个 \(1\)-张量的内积写作 `@`，故上式定义上即

\[
\bigl(\mathrm{R}(\alpha)\,@\,q\bigr)\,@\,\bigl(\mathrm{R}(\beta)\,@\,k\bigr)
=
q\,@\,\bigl(\mathrm{R}(\beta-\alpha)\,@\,k\bigr).
\]

对应为 \(\alpha\leftrightarrow\Theta_{m}\)、\(\beta\leftrightarrow\Theta_{n}\)，从而角空间中 \(\beta-\alpha\leftrightarrow n-m\)。Lean 4 陈述为矩阵版 [Matrix.DotMulSRotary.eq.Dot_MulRotarySub](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub)。

**定理 8.1**（RoFormer 配对）。对 \(\alpha,\beta\in\mathbb{R}^{d}\) 与 \(q,k\in\mathbb{R}^{d+d}\)，上式成立。

矩阵版在 Lean 中由一般化的 [Matrix.DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub...](?lemma=Matrix.DotMulVecSRotaryOn.eq.Dot_MulVecRotaryOnSub.All_Eq_AddSumS_Get_Get.All_Any_In_BraceGetS.All_NeGetS.Injective.Injective) 直接实例化；数学内容是如下链条。先把向量–矩阵积挪过内积：

\[
(\mathrm{R}(\alpha)\,@\,q)\,@\,(\mathrm{R}(\beta)\,@\,k)
=
\bigl(q\,@\,\mathrm{R}(\alpha)^{\top}\bigr)\,@\,(\mathrm{R}(\beta)\,@\,k).
\]

向量–矩阵–向量情形的 `@` 结合律（实例 `vmv`）给出

\[
\bigl(q\,@\,\mathrm{R}(\alpha)^{\top}\bigr)\,@\,(\mathrm{R}(\beta)\,@\,k)
=
q\,@\,\bigl(\mathrm{R}(\alpha)^{\top} @ (\mathrm{R}(\beta)\,@\,k)\bigr).
\]

第二次结合（实例 `mmv`）把两个旋转矩阵拉到一起：

\[
\mathrm{R}(\alpha)^{\top} @ (\mathrm{R}(\beta)\,@\,k)
=
\bigl(\mathrm{R}(\alpha)^{\top} @ \mathrm{R}(\beta)\bigr)\,@\,k.
\]

定理 7.1 把矩阵积换成角差上的单个旋转矩阵 \(\mathrm{R}(\alpha)^{\top}@\mathrm{R}(\beta)=\mathrm{R}(\beta-\alpha)\)。代回即得配对式。

定理 8.1 中没有 token 下标，也没有 \(\Theta\) 上的频率表。古典记号 \(\mathrm{R}_{\Theta,n-m}\) 在下一小节、用 \(\theta_{i}=i\,\tau\) 把 \(\beta-\alpha\) 认成 \(\theta\) 的一行之后恢复。

同一配对在交错布局上同样成立：\((\mathrm{R}'(\alpha)\,q)^{\top}(\mathrm{R}'(\beta)\,k)=q^{\top}\mathrm{R}'(\beta-\alpha)\,k\)，矩阵版为 [Matrix.DotMulSRotary%27.eq.Dot_MulRotary%27Sub](?lemma=Matrix.DotMulSRotary%27.eq.Dot_MulRotary%27Sub)。

## 8.2 线性频率

相对*下标*——用 \(\theta\) 自身的一行替换 \(\theta_{k}-\theta_{i}\)——需要 \(\theta\) 各行之间的关系。

**定义 8.2**（线性频率假设）。张量 \(\theta\in\mathbb{R}^{n\times d}\) 对 token 下标线性，是指存在 \(\tau\in\mathbb{R}^{d}\) 使

\[
\theta = \bigl[\,i < n\,\bigr]\;(\tau\cdot i)
\qquad\text{即}\qquad
\theta_{i} = i\,\tau\in\mathbb{R}^{d}.
\]

Lean 中此假设为 `hθ : θ = [i < n] (τ * (i : ℝ))`。标准 RoPE 是实例 \(\tau_{p}=\lambda/b^{p/d}\)。下列引理从不提及 \(b\) 或 \(\lambda\)。

**引理 8.3**（[Matrix.RotarySubGetS.eq.PowRotaryGet_NatAbsSub__Sign.of.Eq_Stack_SMul](?lemma=Matrix.RotarySubGetS.eq.PowRotaryGet_NatAbsSub__Sign.of.Eq_Stack_SMul)）。在定义 8.2 下，对所有 \(i,j:\mathrm{Fin}\,n\)，

\[
\mathrm{R}(\theta_{j}-\theta_{i})
=
\begin{cases}
\mathrm{R}(\theta_{j-i}) & \text{若 }j\ge i,\\
\mathrm{R}(\theta_{i-j})^{\top} & \text{若 }j<i.
\end{cases}
\]

非负支是 \(\theta_{j}-\theta_{i}=\theta_{j-i}\)。负支是 \(\theta_{j}-\theta_{i}=-(\theta_{i}-\theta_{j})=-\theta_{i-j}\) 加引理 6.1。库证明用 `erw [if_pos]` / `erw [if_neg]`：普通 `rw` 打不着 \(\mathrm{Fin}\,n\) 上 `GetElem` 的 \(\le\) 实例。

必要性（我们不另写引理）略弱：\(\mathrm{R}\) 只经 \((\cos,\sin)\) 依赖角度，故 \(j\ge i\) 时分量地 \(\theta_{j}-\theta_{i}\equiv\theta_{j-i}\pmod{2\pi}\) 已够。定义 8.2 是该同余的干净生成元。我们保留张量相等而非同余，以免另发展 \(2\pi\mathbb{Z}\)。

## 8.3 Softmax 注意力

设 \(Q,K,V\in\mathbb{R}^{n\times(d+d)}\)，写 \(R(i):=\mathrm{R}(\theta_{i})\)。RoPE 注意力映射为

\[
\operatorname{softmax}\!\left(\frac{Q^{R} (K^{R})^{\top}}{\sqrt{d+d}}\right) @ V,
\qquad
Q^{R}_{i} = R(i)\,@\,Q_{i},\quad
K^{R}_{i} = R(i)\,@\,K_{i}.
\]

**定理 8.4**（相对 softmax，[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main)）。Lean 陈述不含温度因子：它以上式中的 \(\tilde Q=Q/\sqrt{d+d}\) 为输入，即缩放先作用于 query 再调用引理。在定义 8.2 下，上式等于

\[
\Biggl[i < n\Biggr]\Biggl[j < d+d\Biggr]
\frac{
\sum_{k}
V_{k,j}\,
e^{\bigl(
Q_{i} @ (\mathrm{Rel}(i,k)\,@\,K_{k})
\big/\sqrt{d+d}
\bigr)}
}{
\sum e^{\bigl(
(R(i)\,@\,Q_{i})
@
(K^{R})^{\top}
\big/\sqrt{d+d}
\bigr)}
},
\]

其中相对矩阵来自引理 8.3，

\[
\mathrm{Rel}(i,k)
=
\begin{cases}
R(k-i) & \text{若 }k\ge i,\\
R(i-k)^{\top} & \text{若 }k<i,
\end{cases}
\]

分母是 query \(i\) 整行 logit（形状 \([n]\)）的指数和，仍保持旋转形式。

证明是按堆展开 softmax（[Matrix.MulSoftmaxDivMul_T_Sqrt.eq.Stack_DivSumS](?lemma=Matrix.MulSoftmaxDivMul_T_Sqrt.eq.Stack_DivSumS)），再在每个分子项上对 \((i,k)\) 用定理 8.1、对所得角差用引理 8.3。对 \(Q,K,V\) 无额外假设。

两点簿记与 Lean 陈述完全对齐。第一，\(\mathrm{Rel}\) 用 \(R\) 绑定，不再第二次写出 `rotaryMatrix`，故相对矩阵定义上就是旋转矩阵或其转置。第二，配分函数不用 \(\mathrm{Rel}\) 改写：它仍是 \(\sum e^{(R(i)@Q_{i})@(K^{R})^{\top}/\sqrt{d+d}}\)。两种形式由同一配对相等，但已认证的恒等式只改写乘 \(V\) 的那些权重。

这就是「RoPE 是相对位置编码」的含义：旋转作用之后，每个未归一化权重是未旋转 query 与只依赖 \(k-i\) 的矩阵所旋转的 key 的普通内积。交错布局上同一归约处处由共轭得到（[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#interleave](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#interleave)，[Matrix.Rotary'.eq.MulMul_Rotary](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary)）。

## 8.4 二维 RoPE

视觉 transformer 把 token \(i\) 放在网格的第 \(r_{i}\) 行、第 \(c_{i}\) 列，每个轴各有一组频率表 \(\tau^{r}\in\mathbb{R}^{d^{r}}\)、\(\tau^{c}\in\mathbb{R}^{d^{c}}\)。网格点 \((a,b)\) 取对半块旋转

\[
\mathrm{R}(a,b):=\mathrm{R}\bigl((a\cdot\tau^{r})\mathbin{+\mkern-4mu+}(b\cdot\tau^{c})\bigr)\in\mathbb{R}^{(d^{r}+d^{c})\times(d^{r}+d^{c})},
\]

作用于 \(2(d^{r}+d^{c})\) 维嵌入；交错布局把 \(\mathrm{rot}\) 换成 \(\mathrm{rot}'\)。token \(i\) 携带 \(\mathrm{R}_{r_{i},c_{i}}\)。

**定理 8.5**（二维相对 softmax，[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary2d](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary2d) 与 [rotary'2d](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary%272d)）。记 \(A_{i}:=\mathrm{R}_{r_{i},c_{i}}Q_{i}\)、\(B_{i}:=\mathrm{R}_{r_{i},c_{i}}K_{i}\)。对每个 \(Q,K,V\in\mathbb{R}^{n\times 2(d^{r}+d^{c})}\)，

\[
\bigl([i<n]\,A_{i}\;[i<n]\,B_{i}^{\top}\bigr)_{\mathrm{softmax}}V
=
\Biggl[i<n\Biggr]
\frac{\sum_{j}V_{j}\,e^{Q_{i}\cdot(\Delta_{\mathrm{R}}(i,j)K_{j})}}{\sum_{j}e^{A_{i}\cdot B_{j}}},
\]

其中

\[
\Delta_{\mathrm{R}}(i,j):=\mathrm{R}_{\lvert r_{j}-r_{i}\rvert,0}^{\operatorname{sign}(r_{j}-r_{i})}\,\mathrm{R}_{0,\lvert c_{j}-c_{i}\rvert}^{\operatorname{sign}(c_{j}-c_{i})}
\]

是网格旋转在绝对行列偏移处的带符号幂。

**因式分解。** 定理 8.5 的相对矩阵是各轴一维相对旋转的乘积：

\[
\Delta_{\mathrm{R}}(i,j)=\Delta_{r}(r_{i},r_{j})\,\Delta_{c}(c_{i},c_{j}),\qquad
\Delta_{r}(a,b):=\mathrm{R}^{\operatorname{sign}(b-a)}_{\lvert b-a\rvert,0},\quad
\Delta_{c}(a,b):=\mathrm{R}^{\operatorname{sign}(b-a)}_{0,\lvert b-a\rvert}.
\]

每个因子只转动自己那一轴的频率，故二者可交换，乘积次序无关。同一条分解在单个 token 的旋转上、取幂之前就成立：

\[
\mathrm{R}(a,b)=\mathrm{R}\bigl((a\cdot\tau^{r})\mathbin{+\mkern-4mu+}0\bigr)\;\mathrm{R}\bigl(0\mathbin{+\mkern-4mu+}(b\cdot\tau^{c})\bigr),
\]

因为 \(\mathrm{R}\) 在平面 \((j,j+d)\) 上分块对角，而角度为 \(\alpha_{j}+\beta_{j}\) 的平面旋转正是角度 \(\alpha_{j}\) 与 \(\beta_{j}\) 两个平面旋转之积。所以二维相对位置编码不是一个新矩阵：它因式分解为分别作用于行轴与列轴的一维编码。

于是 token \(i,j\) 之间的权重只依赖行差 \(r_{j}-r_{i}\) 与列差 \(c_{j}-c_{i}\)，与这一对落在网格何处无关。两个差都非负时，\(\Delta_{\mathrm{R}}(i,j)\) 就是差分处的网格旋转（[Matrix.MulT_Get.eq.Get_Sub.Ge.Ge](?lemma=Matrix.MulT_Get.eq.Get_Sub.Ge.Ge)）。与定理 8.4 一样，Lean 陈述不含温度因子：应用时传入 \(Q/\sqrt{d^{r}+d^{c}}\)，把缩放吸收进 query。

## 8.5 三维 RoPE

对视频中的 token，可以用 \(r_i,c_i,z_i\) 分别表示行、列和帧序号。每个轴都有自己的频率向量 \(\tau^r,\tau^c,\tau^z\)，长度分别为 \(d^r,d^c,d^z\)。将三组角度依次拼接，得到

\[
\alpha_i=(r_i\tau^r)\mathbin{+\mkern-4mu+}(c_i\tau^c)\mathbin{+\mkern-4mu+}(z_i\tau^z).
\]

**定理 8.6**（三维相对 softmax，[对半布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary3d) 与 [交错布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary%273d)）。令 \(D=d^r+d^c+d^z\)，取 \(Q,K,V\in\mathbb{R}^{n\times 2D}\)。在选定的布局下，记 \(R_i=\mathrm{R}(\alpha_i)\)，查询向量已吸收缩放因子。由旋转配对恒等式，

\[
\begin{aligned}
s_{ij}&=(R_i Q_i)^\top(R_j K_j)
       = Q_i^\top \mathrm{R}(\alpha_j-\alpha_i)K_j,\\
Y_i&=\frac{\sum_j e^{s_{ij}} V_j}{\sum_j e^{s_{ij}}}.
\end{aligned}
\]

这里的角度差由 \((r_j-r_i)\tau^r\)、\((c_j-c_i)\tau^c\) 和 \((z_j-z_i)\tau^z\) 拼接而成。Lean 将相对旋转写成三个轴向旋转的乘积。每个轴按坐标差的绝对值取旋转，再按差的符号取正一次幂、单位矩阵或逆矩阵。例如，两个 token 位于同一行、同一列时，只有帧差影响相对旋转。

# 9 形式化工件

已完成陈述的交互可视化：

- 相对 softmax：[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#main)
- 二维相对 softmax：[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary2d](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary2d) 与 [rotary'2d](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary%272d)
- 三维相对 softmax：[对半布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary3d) 与 [交错布局](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#rotary%273d)
- RoFormer 配对：[DotMulSRotary.eq.Dot_MulRotarySub](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub)
- 共轭 \(R'=P^{\top}RP\)：[Matrix.Rotary%27.eq.MulMul_Rotary](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary)
- Hugging Face 矩阵：[Matrix.Rotary.eq.VstackHstackSSMulS_1](?lemma=Matrix.Rotary.eq.VstackHstackSSMulS_1)
- RoFormer 矩阵：[Matrix.Rotary%27.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary)
- 实现：[Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend)
- 加法群律：[Real.Mul_Rotary.eq.RotaryAdd](?lemma=Real.Mul_Rotary.eq.RotaryAdd)
- 正交：[Matrix.MulT_Rotary.eq.Eye](?lemma=Matrix.MulT_Rotary.eq.Eye)

源码：<https://github.com/math-proof/lemma>。表中每个模块均 `lake build` 通过。

所用余弦、正弦事实先在 \(\mathbb{R}\) 上证明，矩阵引理直接在 \(\mathrm{Fin}\,d\to\mathbb{R}\) 上引用它们。分层是故意的：旋转证明从不把矩阵实现展开到对应向量引理之外。

## 9.1 引理依赖

[引理依赖图](?caller=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS)

# 10 讨论与限度

**检验了什么，没检验什么。** 我们认证的是张量相等，不是近似质量、长度外推，也不是 RoPE 与训练权重的相互作用。定理 8.4 对每一 \(Q,K,V\) 与每一线性 \(\theta\) 都是恒等式；它不说训练模型在推理时以某种特定方式使用相对矩阵，也不说注意力随距离衰减[[8]](https://arxiv.org/abs/2410.06205)。

**布局。** 两种配对都形式化了（[Matrix.Rotary.eq.VstackHstackSSMulS_1](?lemma=Matrix.Rotary.eq.VstackHstackSSMulS_1)，[Matrix.Rotary'.eq.Rotary](?lemma=Matrix.Rotary%27.eq.Rotary)）；置换引理为 [Matrix.Rotary'.eq.MulMul_Rotary](?lemma=Matrix.Rotary%27.eq.MulMul_Rotary)。Kernel 实现（[Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend)）与矩阵版配对（[Matrix.DotMulSRotary.eq.Dot_MulRotarySub](?lemma=Matrix.DotMulSRotary.eq.Dot_MulRotarySub)）写在 Hugging Face 布局上；交错版本（[Matrix.MulVecRotary%27.eq.Stack_IteEqMod_20_AddMulSGet](?lemma=Matrix.MulVecRotary%27.eq.Stack_IteEqMod_20_AddMulSGet)，[Matrix.DotMulSRotary'.eq.Dot_MulRotary'Sub](?lemma=Matrix.DotMulSRotary%27.eq.Dot_MulRotary%27Sub)，[Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#interleave](?lemma=Matrix.MulSoftmaxMul_TGetDotGet_Slice_T.eq.Stack_DivSumS#interleave)）由共轭直接得到。RoFormer 布局上匹配的矩阵恒等式为 [Matrix.MulT_Rotary'.eq.Rotary'Sub](?lemma=Matrix.MulT_Rotary%27.eq.Rotary%27Sub)。

**频率。** 定义 8.2 对引理 8.3 充分，且严格弱于古典几何表。它并非必要：任何满足 \(\theta_{k}-\theta_{t}\equiv\theta_{k-t}\pmod{2\pi}\) 的 \(\theta\) 给出同一 \(\mathrm{R}\)。

**多轴 RoPE。** 定理 8.5 和 8.6 分别处理二维和三维网格。每个轴都采用线性角度表，各轴可选用不同的频率和维数。

# 11 结语

RoPE 的代数骨架，是关于平面旋转块矩阵的少数几条恒等式，布局可以是 Hugging Face 对半，也可以是苏剑林等的交错。我们在 Lean 4 中陈述了这两种矩阵，证明它们被固定的奇偶聚集共轭，并在两种布局上证明了 kernel 求值、自由角的正交与加法群律、RoFormer 配对，以及线性频率假设下 softmax 注意力的相对偏移形式。二维和三维网格情形按轴逐块复用同一批恒等式。引言中点名的模块即该发展的公开接口。

# 参考文献

[1] Jianlin Su, Yu Lu, Shengfeng Pan, Murtadha Ahmed, Bo Wen, Yunfeng Liu. RoFormer: Enhanced Transformer with Rotary Position Embedding. [arXiv:2104.09864](https://arxiv.org/abs/2104.09864), 2021.

[2] Jianlin Su, Murtadha Ahmed, Yu Lu, Shengfeng Pan, Bo Wen, Yunfeng Liu. RoFormer: Enhanced Transformer with Rotary Position Embedding. *Neurocomputing* 568:127063, 2024.

[3] Hugging Face. Utilities for Rotary Embedding. 2026. <https://github.com/huggingface/transformers/blob/main/docs/source/en/internal/rope_utils.md>

[4] Ashish Vaswani et al. Attention Is All You Need. NeurIPS, volume 30, 2017. <https://arxiv.org/abs/1706.03762>

[5] Hugo Touvron et al. LLaMA: Open and Efficient Foundation Language Models. [arXiv:2302.13971](https://arxiv.org/abs/2302.13971), 2023.

[6] Haiping Liu et al. Rethinking RoPE: A Mathematical Blueprint for \(N\)-dimensional Rotary Positional Embedding. [arXiv:2504.06308](https://arxiv.org/abs/2504.06308), 2025.

[7] Yifan Zhang et al. Group Representational Position Encoding. [arXiv:2512.07805](https://arxiv.org/abs/2512.07805), 2025.

[8] Federico Barbero et al. Round and Round We Go! What makes Rotary Positional Encodings useful? ICLR, 2025. [arXiv:2410.06205](https://arxiv.org/abs/2410.06205).

[9] Bowen Peng, Jeffrey Quesnelle, Honglu Fan, Enrico Shippole. YaRN: Efficient Context Window Extension of Large Language Models. [arXiv:2309.00071](https://arxiv.org/abs/2309.00071), 2023.

[10] Peter Shaw, Jakob Uszkoreit, Ashish Vaswani. Self-Attention with Relative Position Representations. NAACL-HLT, 2018. <https://aclanthology.org/N18-2074/>

[11] Ofir Press, Noah A. Smith, Mike Lewis. Train Short, Test Long: Attention with Linear Biases Enables Input Length Extrapolation. ICLR, 2022. [arXiv:2108.12409](https://arxiv.org/abs/2108.12409).

[12] Leonardo de Moura, Sebastian Ullrich. The Lean 4 Theorem Prover and Programming Language. CADE 28, 2021.

[13] The mathlib Community. The Lean Mathematical Library. CPP, 2020.

[14] Mathlib community. The Lean mathematical library. 2026. <https://leanprover-community.github.io/mathlib4_docs/>
