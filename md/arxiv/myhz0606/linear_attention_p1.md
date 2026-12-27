# LinearAttention系列解读(一)：Transformers Are RNNs

作者：[莫叶何竹🍀](http://myhz0606.com/article/linear_attention_p1) · [原文](http://myhz0606.com/article/linear_attention_p1) · [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/)

> 本版将原文转换为 Markdown，并在正文中添加 Lean 形式化证明链接。沿用原文许可协议。

## 引言

经典的Transformer架构，在目前的大模型时代取得了巨大成功。但其核心组件Self-Attention的时空复杂度都为\(\mathcal{O}(T^2)\),\(T\)为输入序列的长度。

\[
\text{Attention}(X) = \mathrm{Softmax}(\frac{QK^T}{\sqrt{d}})V \tag{1}
\]

- \(X,Q,K,V \in \mathbb{R}^{T\times d}\)

[Flash-attenion](https://arxiv.org/abs/2205.14135)技术利用[online-softmax](https://arxiv.org/abs/1805.02867)，分块计算等技巧，将标准的self-attention的空间复杂度降低到\(\mathcal{O}(T)\)，时间复杂度仍是\(\mathcal{O}(T^2)\)，大幅降低长序列训练、推理的显存消耗。

而本文想要探究的Linear Attention对self-Attention算法进行了重新设计。

下面来看具体的做法。

## 回顾经典的Self-Attention

对于self-attention，从vector view可以写作下面的形式

\[
\underbrace{Y}_{T\times d}=
\operatorname{softmax}_{\mathrm{row}}\left(
\frac{\underbrace{Q}_{T\times d}\,\underbrace{K^{\top}}_{d\times T}}{\sqrt d}
+
\underbrace{
\begin{bmatrix}
0&-\infty&\cdots&-\infty\\
0&0&\cdots&-\infty\\
\vdots&\vdots&\ddots&\vdots\\
0&0&\cdots&0
\end{bmatrix}
}_{T\times T\ \text{(causal mask)}}
\right)\underbrace{V}_{T\times d}
\]

\[
\begin{aligned}
\begin{bmatrix}y_1 \\ y_2 \\ \vdots \\  y_T \end{bmatrix}  &= \mathrm{softmax}_{\mathrm{row}} \bigg ( \frac{\begin{bmatrix}q_1 \\ q_2 \\ \vdots \\  q_T \end{bmatrix}\begin{bmatrix}k_1^T , k_2^T , \cdots ,  k_T^T \end{bmatrix}}{\sqrt{d}} + M\bigg ) \begin{bmatrix}v_1 \\ v_2 \\ \vdots \\  v_T \end{bmatrix}
\end{aligned}\tag{2}
\]

- \(q_i, k_i \in \mathbb{R}^{1\times d}\)

对于\(\forall t \in [1,2, \cdots T]\)

\[
y_t =\frac{\sum_{j=1}^{T} e^{ \frac{q_{t}k_j^T}{\sqrt{d}} + m_{tj}} v_j }
{\sum_{j=1}^{T}e^{ \frac{q_{t}k_j^T}{\sqrt{d}} + m_{tj}}}
\tag{3}
\]

若为full-attention

\[
m_{ij} =  0 \tag{4}
\]

此时

\[
y_t =\frac{\sum_{j=1}^{T} e^{ \frac{q_{t}k_j^T}{\sqrt{d}}} v_j }
{\sum_{j=1}^{T}e^{ \frac{q_{t}k_j^T}{\sqrt{d}}}}
\tag{5}
\]

若为causal attention

\[
m_{ij} = \begin{cases} 0 & j\leq i \\ -\infty & \text{else} \end{cases} \tag{6}
\]

此时

\[
y_t =\frac{\sum_{j=1}^{t} e^{ \frac{q_{t}k_j^T}{\sqrt{d}} } v_j }
{\sum_{j=1}^{t}e^{ \frac{q_{t}k_j^T}{\sqrt{d}}}}
\tag{7}
\]

> Lean 注：[追加 token 保持已有 causal attention 输出不变](/lean/?lemma=Matrix.GetMul_Vstack.eq.Mul)。

在generation阶段，时刻\(t\)下，可以[复用过去时间步计算的key，value](/lean/?lemma=Matrix.VecMulSoftmaxVecMul_T_Vstack.eq.DivAddS)

\[
K_{<t}=
\begin{bmatrix}
k_1\\k_2\\\vdots\\k_{t-1}
\end{bmatrix},
\qquad
V_{<t}=
\begin{bmatrix}
v_1\\v_2\\\vdots\\v_{t-1}
\end{bmatrix}
\tag{8}
\]

\(K_{<t},V_{<t}\)也就是常说的KV-cache

从上面的式子可见，随着生成序列的增加，需要存储的[KV-cache线性增加](/lean/?lemma=Nat.Sum.eq.Square.et.Sum_Add.eq.MulMul2.et.AddSum.eq.AddSquare)，既有显存存储瓶颈，也有带宽瓶颈。

为了降低原生CausalTransformer的KV-cache，业内设计了很多优秀的算法，如GQA，MQA，MLA等

## Classic Linear Attention的做法

本文将介绍另一类技术路线：LinearAttention

回顾经典的softmax attention,在时刻\(t\)的输出为

\[
y_t =\frac{\sum_{j=1}^{t} e^{ \frac{q_{t}k_j^T}{\sqrt{d}} } v_j }
{\sum_{j=1}^{t}e^{ \frac{q_{t}k_j^T}{\sqrt{d}}}} 
\tag{9}
\]

其可以[抽象](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivSumS)为

\[
y_t =\frac{\sum_{j=1}^{t}\mathrm{sim}(q_t, k_j) v_j }
{\sum_{j=1}^{t} \mathrm{sim}(q_t, k_j)  } 
\tag{10}
\]

对于标准的softmax attention,\(\mathrm{sim}(q_t, k_j) = e^{ \frac{q_{t}k_j^T}{\sqrt{d}}}\)

Linear Attention 用另一种方法设计这个相似度函数，其定义为

\[
y_t =\frac{\sum_{j=1}^{t} \phi(q_t) \phi(k_j)^T  v_j }
{\sum_{j=1}^{t} \phi(q_t) \phi(k_j)^T  } 
\tag{11}
\]

这样设计有一个很大的好处，此时可以将\(\phi(q_t)\)[移出求和符号](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMul_MulTGet_SliceAdd_1_Dot_Sum)

\[
y_t =\frac{ \phi(q_t)\sum_{j=1}^{t}  \phi(k_j)^T  v_j }
{\phi(q_t) \sum_{j=1}^{t}  \phi(k_j)^T  } 
\tag{12}
\]

论文将\(\phi(\cdot)\)定义为：

\[
\phi(x) = \mathrm{elu}(x)+1 \tag{13}
\]

以保证[相似度权重为正](/lean/?lemma=Matrix.RowStochastic.et.All_IffGt_0Le)。

> Lean 注： [ELU+1 严格为正](/lean/?lemma=Real.GtAddElu_10)。

从上式可见，在generation阶段，时刻\(t\)下，可以[复用过去时间步的状态](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0)

\[
\begin{aligned}
S_{<t}=S_{t-1} &= \sum_{j=1}^{t-1}  \phi(k_j)^T  v_j, \quad &S_{t-1} \in \mathbb{R}^{d\times d} \\
Z_{<t}=Z_{t-1} &= \sum_{j=1}^{t-1}  \phi(k_j)^T, \quad &Z_{t-1} \in \mathbb{R}^{d\times 1}
\end{aligned}
\tag{14}
\]

[式子12](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMul_MulTGet_SliceAdd_1_Dot_Sum)可写作

\[
\begin{aligned}
y_t &= \frac{ \phi(q_t)S_t}
{\phi(q_t) Z_t } \\
& = \frac{ \phi(q_t)[\boxed{S_{t-1}} + \phi(k_t)^Tv_t]}
{\phi(q_t) [\boxed{Z_{t-1}} + \phi(k_t)^T] }
\end{aligned}
\tag{15}
\]

从上可见，LinearAttention的“KV-cache”是[恒定的](/lean/?lemma=Nat.Sum.eq.Square.et.Sum_Add.eq.MulMul2.et.AddSum.eq.AddSquare)，不会随着序列的增加而增加。

> Lean 注：固定宽度 \(d\) 时，状态恰含 \(d^2+d\) 个实数坐标。

> 注意，论文中的公式与本文差一个转置，这是因为本文将\(q_t\)定义成行向量。  
> 通常为了数值稳定性，分母会加一个\(\epsilon\)

在训练阶段，当然也可以类似softmax attention，写成[矩阵乘法的形式](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMul_MulTGet_SliceAdd_1_Dot_Sum)并行计算，如：

\[
\begin{aligned}
\mathrm{LinearAttention}(X) &= \begin{bmatrix}
y_1 \\
y_2 \\
\vdots \\
y_T
\end{bmatrix}
 = \begin{bmatrix}
\frac{ \phi(q_1) \phi(k_1)^T  v_1 }
{ \phi(q_1) \phi(k_1)^T  }  \\
\frac{ \sum_{j=1}^{2}\phi(q_2) \phi(k_j)^T  v_j }
{\sum_{j=1}^{2} \phi(q_2) \phi(k_j)^T  } \\
\vdots \\
\frac{ \sum_{j=1}^{T}\phi(q_T) \phi(k_j)^T  v_j }
{\sum_{j=1}^{T} \phi(q_T) \phi(k_j)^T  }
\end{bmatrix} \\
&=
\mathrm{SumNormalize}
\left (
 \begin{bmatrix}
 \phi(q_1) \phi(k_1)^T & 0 & \cdots & 0 \\
 \phi(q_2) \phi(k_1)^T &  \phi(q_2) \phi(k_2)^T & \cdots & 0 \\
 \vdots & \vdots &\ddots &\vdots \\
 \phi(q_T) \phi(k_1)^T &  \phi(q_T) \phi(k_2)^T & \cdots &  \phi(q_T) \phi(k_T)^T
\end{bmatrix}
\right )
\begin{bmatrix}
v_1 \\
v_2 \\
\vdots \\
v_T
\end{bmatrix} \\
& = 
\mathrm{SumNormalize}  \left(\phi(Q) \phi(K)^T \odot M \right)V
\end{aligned}
\tag{16}
\]

令 \(A = \phi(Q) \phi(K)^T \odot M\),上式可以简写为

\[
\mathrm{LinearAttention}(X) = \mathrm{Diag}(A\mathbf{1})^{-1}AV \tag{17}
\]

其中\(M\)是causal mask

\[
m_{ij} = \begin{cases} 1 & j\leq i \\ 0 & \text{else} \end{cases} \tag{18}
\]

> 这里需要注意与softmax based attention的区别，softmax based attention是加性的mask，linear attention是乘性的mask。这是因为：  
> softmax有指数运算，因此设置\(m_{ij}=0 \quad \text{if} \; j\leq i \; \text{else} \; -\infty\)，从而\(e^{0}=1, e^{-\infty}=0\)

式16的算式时空复杂度为\(\mathcal{O}(T^2)\)。因此，实际实现中，还是会采用[递推的方式计算](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0)\(y_t\)，此时

\[
\begin{aligned}
&S_0 = 0, Z_0 = 0 \\
& Y = [0, 0, \cdots, 0]\\
&\text{for t = 1, ..., T} \\
& \qquad S_t = S_{t-1} + \phi(k_t)^Tv_t \\
& \qquad Z_t = Z_{t - 1} + \phi(k_t)^T \\
& \qquad Y[t] = \frac{\phi(q_t)S_t}{\phi(q_t)Z_t + \epsilon} \\
\end{aligned}
\tag{19}
\]

如果考虑[整个transformer block](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0) (忽略layernorm，multi-head)

\[
\begin{aligned}
&\mathrm{Initial:} \\
&\quad S_0 = 0, Z_0 = 0 \\
&\quad  O = [0, 0, \cdots, 0]\\
& \quad x \in \mathbb{R}^{T \times d};W_q, W_k,W_v \in \mathbb{R}^{d \times d} \\
&\text{for t =1,...,T} \\
& \qquad S_t = S_{t-1} + \phi(x_tW_k)^T(x_tW_v) \\
& \qquad Z_t = Z_{t - 1} + \phi(x_tW_k)^T \\
& \qquad O[t] = \mathrm{FFN}\left(\frac{\phi(x_tW_q)S_t}{\phi(x_tW_q)Z_t+\epsilon} + x_t\right ) \\
\end{aligned}
\tag{20}
\]

> Lean 注：[追加输入行保持已有 transformer block 输出不变](/lean/?lemma=Matrix.All_EqGetS.All_EqGetS.Le)。

> 这里需要注意softmax attention利用online softmax的技巧，也能写成[递推形式](/lean/?lemma=Vector.DivAddS.eq.DotSoftmax_Append)。二者attention的核心区别点是如何定义“相似”，这个定义方法决定了“kv-cache”的形式。linear attention是固定维度的前缀和，softmax attention会随序列增长而不断拼接  
> online softmax相关的内容可见：  
> [http://myhz0606.com/article/flash_attn](http://myhz0606.com/article/flash_attn)  
> 或者论文：[https://arxiv.org/abs/1805.02867](https://arxiv.org/abs/1805.02867)

算法流程20用RNN的形式，重写了transformer block的计算流程。也映射了论文的标题《Transformers Are RNNs》，即带 causal mask 的 Linear Attention 可以[等价写成一个拥有矩阵状态的 RNN](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMulGetS.All_EqGet_Add_1AddGetS.All_EqGet_Add_1Add_VecMulVecGetS.EqGet_0.EqGet_0)。

注意⚠️，虽然写成了上述递归形式，但并不意味着训练时需要串行计算（也无需用式16的矩阵形式）。显然\(S_t, Z_t\)从计算上本质都是求前缀和，因此可以用并行扫描来实现并行化。前缀扫描相关的知识可以参考我之前的blog：[http://myhz0606.com/article/mini_rnn](http://myhz0606.com/article/mini_rnn)

> Lean 注：[分块并行线性注意力](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.VstackMulDiv_TSum₁_Get_Slice_Stack_DivVecMulGet_Add)与完整的因果线性注意力给出相同的输出。分块前的历史状态与块内各位置的局部前缀状态可以独立计算，再相加并归一化。

## Classic Linear Attention的局限性

**1 短序列场景下，缓存和计算未必占优**

> Lean 注：这里的计算量比较仅统计递推计算与两个稠密矩阵乘法的标量乘法次数，未计入特征映射、投影、加法、取倒数或实际运行耗时。

下表为linear attention与softmax attention在时刻\(t\)下的cache

|  | cache | 元素个数 |
| --- | --- | --- |
| Linear Attention | \(S_{<t} \in \mathbb{R}^{d\times d},Z_{<t} \in \mathbb{R}^{d}\) | \(d^2+d\) |
| Softmax Attention | \(K_{<t}, V_{<t} \in \mathbb{R}^{(t-1)\times d}\) | \(2(t-1)d\) |

临界点：

\[
d^2+d>2(t-1)d
\quad\Longleftrightarrow\quad
t<\frac{d+3}{2}
\]

从中可见，若序列较短(约小于\(d/2\))时，linear attention需要的cache反而更多。

**2 长序列表达能力受限**

随生成序列长度的增加，经典的linear attention会持续将外积\(\phi{(k_t)}^Tv_t\)用累加的方式更新到state。这至少有2个问题：

> Lean 注：[外积之和等于矩阵乘积](/lean/?lemma=Matrix.Sum_VecMulVecGetS.eq.MulT)。公式 (15) 的状态读取等式见[单行输出](/lean/?lemma=Matrix.MulDiv_TSum₁.eq.Stack_DivVecMul_MulTGet_SliceAdd_1_Dot_Sum)。

1. Linear attention的memory是有限的，随着序列的增长，这个[有限的memory](/lean/?lemma=Matrix.NotInjectiveFun_Sum_VecMulVecGetS.Lt)会成为瓶颈。

   Lean 注：固定键矩阵，若 token 数 \(n\) 大于键特征维度 \(r\)，且值维度 \(p>0\)，不同值序列可能产生相同状态。该定理刻画映射的非单射性。

2. linear attention的memory更新机制太过“粗暴”。直接用累加的方式对整个memory进行更新，新旧信息很难无损叠加，易产生[memory collision](/lean/?lemma=Matrix.NotInjectiveFun_Sum_VecMulVecGetS.Lt).

针对第一点，目前较多的解决方案是采用linear attention和softmax attention交替的hybrid transformer架构。目前较多采用3:1的配比（如[qwen3.5](https://huggingface.co/Qwen/Qwen3.5-397B-A17B/blob/main/config.json)），即3层linear attention后，插入1层full attention。相关研究可以参考[《A Systematic Analysis of Hybrid Linear Attention》](https://arxiv.org/abs/2507.06457)

针对第二点，后续很多linear attention的改进工作设计了更精细的状态更新机制。如[mamba2](https://arxiv.org/abs/2405.21060)给state update的更新机制引入gate，使其能够“遗忘”历史信息；[DeltaNet](https://arxiv.org/pdf/2102.11174)引入delta-rule，根据当前key的读取误差定向修正状态；[gated deltanet](https://arxiv.org/abs/2412.06464) 引入decay gate和delta rule，同时支持遗忘和精确写入。详细的原理后续博文介绍。

## 小结

本文详细介绍了经典的linear attention提出的motivation和算法原理。并对其局限性做了讨论。若有问题，欢迎指出～

## 参考文献

[Transformers are RNNs: Fast Autoregressive Transformers with Linear Attention](https://arxiv.org/abs/2006.16236)

[FlashAttention: Fast and Memory-Efficient Exact Attention with IO-Awareness](https://arxiv.org/abs/2205.14135)

[A Systematic Analysis of Hybrid Linear Attention](https://arxiv.org/abs/2507.06457)

[Transformers are SSMs: Generalized Models and Efficient Algorithms Through Structured State Space Duality](https://arxiv.org/abs/2405.21060)

[Linear Transformers Are Secretly Fast Weight Programmers](https://arxiv.org/pdf/2102.11174)

[Gated Delta Networks: Improving Mamba2 with Delta Rule](https://arxiv.org/abs/2412.06464)
