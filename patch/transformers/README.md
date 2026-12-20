# Summary of Transformer Variants for Language Modeling
# Purpose of this Writing
This article discusses and summarizes the variants of the Transformer used in language models, and employs symbolic reasoning methods to prove the arguments in the paper, providing a symbolic derivation approach.

# Position Embedding
## Absolute Position Encoding

In the table, each cell has a row and col coordinate information, and each character in the cell has a line and offset coordinate information. By using absolute position information encoding for spatial feature extraction, four absolute position information tensors are obtained.

Comparison Table of Existing Technologies:

| position embedding algorithm name | weights trainable| arbitrary variable-length input supported | existent technique| 
| --- | --- | --- | --- |
|fixed-length absolute position embedding | yes |no |yes|
|sinusoidal position embedding| no| yes | yes|

Using trainable absolute position information encoding, integer coordinate values of arbitrary length are mapped into a floating-point tensor.

### reference
Interpretation of the Sine Wave Curve: The absolute position information encoding of the sine wave curve is equivalent to the projection of a circular motion onto the imaginary axis.

[sinusoidal](http://www.lemma.cn/py/?module=Tensor.Eq.of.Eq_Stack.Eq_Stack.Eq_ImaginaryUnit.position_representation.sinusoidal)

The actual calculation formula used for the absolute position information encoding of the sine wave curve is as follows:

http://www.lemma.cn/py/?module=geometry.lamda.piece.to.sin.exp.log

Simplified Calculation Expression for the Sine Wave:

http://www.lemma.cn/py/?module=geometry.piece.to.sin.sinusoidal

## Relative Position Encoding

Original Paper on Relative Position Information Encoding:  
https://arxiv.org/abs/1803.02155
[Corresponding Derivation Document](http://www.lemma.cn/py/?module=Tensor.EqSoftmax.of.Eq_Clip.Eq_Clip.bert.position_representation.relative)


The relative offset matrix is represented as:
http://www.lemma.cn/py/?symbol=Matrix

Derivation Document for Multi-Dimensional Relative Distance Information Encoding:
http://www.lemma.cn/py/?module=Tensor.Eq.Dot.Softmax.of.Eq_Clip.Eq_Clip.position_representation.relative.indexed


This relative distance information encoding mathematical model is an extension of one-dimensional text relative position encoding to multi-dimensional text (such as 4-dimensional table text).

In the encoding of hidden layer information, we primarily utilize a stacked transformer with relative position representation neural network.

Within the encoding of hidden layer information, we extract features of the relative positional relationships between cells in the table:

In this table information processing, we are not dealing with a single sentence, but with many sentences that have relative relationships in position, such as relationships between rows and columns, and left-right relationships between cells.

Using the transformer for long-range feature extraction, we also make full use of the positional information (row, col, line, offset) at this time.

The input string is encoded in conjunction with the character (ASCII code of char) in the four-dimensional coordinates (row, col, line, offset) of the table;

a. Apply different attention mechanisms to strings within the same cell and strings in different cells, because the connections between strings within the same cell should have a higher weight than those between different rows.

b. Within the same cell, apply different attention mechanisms to strings on the same line and strings on different lines, because the connections between strings on the same line should have a higher weight than those between different lines.

The implementation principle is: using transformer + relative-positional-embedding (relative position information encoding technology), which is a variant of the transformer used to handle situations that require consideration of relative positional information between characters. It mainly adds the relative position information as an encoding vector into the attention matrix during the calculation of the attention matrix, so that characters that are relatively close to a certain character obtain a larger attention weight, and character vectors that are relatively distant from a certain character obtain a smaller attention weight.


## Rotary Position Embedding

[Original Paper on Rotary Position Information Encoding](https://arxiv.org/abs/2104.09864)
https://kexue.fm/archives/8265

[code](https://nn.labml.ai/transformers/rope/index.html)

### Application
https://arxiv.org/abs/2305.19466

https://arxiv.org/abs/2306.15595

### Original Rotary Position Embedding

capture 1-dimention relative features

The information encoding algorithm for one-dimensional relative position features is suitable for ordinary unstructured text, one-dimensional time series, or situations where the spatial layout information of the text is not considered.

Basic Methematical [Know-how](http://www.lemma.cn/py/?module=Tensor.EqDot.of.Eq_Matrix.rotary)

#### Simplification of Rotary Matrix Multiplication

The corresponding description in the original paper is as follows:
https://arxiv.org/pdf/2104.09864#page=7


definition:

http://www.lemma.cn/py/?module=Tensor.Dot.eq.Stack.of.Eq_Stack.position_representation.rotary

http://www.lemma.cn/py/?module=Tensor.Eq.Dot.Transpose.eq.Stack.of.Eq_Stack.position_representation.rotary

visualization:

http://www.lemma.cn/py/?symbol=cos

in pytorch implementation, there is an alternative definition:

http://www.lemma.cn/py/?module=Tensor.Dot.eq.Add.of.Eq_Mul.Eq_Block.position_representation.rotary

http://www.lemma.cn/py/?module=Tensor.Eq.Dot.Transpose.eq.Add.of.Eq_Mul.Eq_Block.position_representation.rotary

visualization:

http://www.lemma.cn/py/?symbol=sin

#### Orthoganality of Rotary Matrix 
http://www.lemma.cn/py/?module=Tensor.EqInv.of.Eq_Stack.position_representation.rotary

http://www.lemma.cn/py/?module=Tensor.EqDot.of.Eq_Stack.position_representation.rotary

alternative proof:
http://www.lemma.cn/py/?module=Tensor.EqInv.of.Eq_Mul.Eq_Block.position_representation.rotary

http://www.lemma.cn/py/?module=Tensor.EqDot.of.Eq_Mul.Eq_Block.position_representation.rotary

#### Long Term Decay of Rotary Matrix 

http://www.lemma.cn/py/?module=keras.eq_mul.eq_lamda.imply.eq.matmul.softmax.to.lamda.sum.rotary

alternative proof:

http://www.lemma.cn/py/?module=keras.eq_mul.eq_block.imply.eq.matmul.softmax.to.lamda.sum.rotary

##### Abel Transformation
During the verification process of the paper, the Abel Transformation was used, and the derivation method is as follows:

http://www.lemma.cn/py/?module=algebra.is_zero.imply.abs_le.sum

summation by parts/Abel Transformation:  
http://www.lemma.cn/py/?callee=algebra.sum.to.add.by_parts#deep

http://www.lemma.cn/py/?callee=algebra.sum.to.add.Abel

#### Refinement of Rotary Matrix
https://arxiv.org/pdf/2309.16039#page=18

Mathematical Derivation:

http://www.lemma.cn/py/?module=keras.eq_im.eq_matmul.imply.el.interval.position_interpolation_with_adjusted_base_frequency

[A Length-Extrapolatable Transformer](https://arxiv.org/abs/2212.10554)


### General Rotary Position Embedding

This article references the rotation position encoding, which is widely applied in large language models (LLM), along with its principles. Through conjecture and demonstration, it extends this concept to two-dimensional and three-dimensional scenarios, deriving generalized rotation position encoding formulas similar to those in one-dimensional cases. These formulas are suitable for handling the following scenarios:  
1. Code blocks with row number information and vertically aligned features.  
2. Table texts with row and column information, featuring layout and typesetting characteristics.  
3. Two-dimensional and three-dimensional signals such as images and videos.  

A successful positional encoding for vision tasks should meet these [requirements](https://arxiv.org/pdf/2102.10882.pdf) which should be adhered to：

(1) Making the input sequence permutation-variant and providing stronger explicit bias towards translation-equivariance.  
(2) Being inductive and able to handle the sequences longer than the ones during training.  
(3) Having the ability to provide the absolute position to a certain degree.   

#### capture 2-dimention relative features

Basic Methematical Know-how  
http://www.lemma.cn/py/?module=keras.eq_matrix.imply.eq.matmul.plane

##### The Necessity of Extracting Two-Dimensional Layout Information

###### Rich Text with Layout Information in Tables

In the study of table text information extraction, row and column coordinate information is particularly important for understanding and extracting information. For example, text information in the same column often has similar part-of-speech characteristics, while text information in the same row often belongs to the same entity.

Therefore, it is necessary to perform necessary relative position encoding in transformers to extract two-dimensional spatial layout information.

###### Code Blocks with Row and Column Information

During the research on generative code error correction LLM models, the following phenomenon was observed:

The Python interpreter prints the line number of the error message and provides the column range where the key code block causing the error is located (Python 3.10 typically uses ^^^^^ to indicate) after an error occurs during code execution. These row and column information provide crucial error location information in the code error correction model, which is beneficial for the error correction model to correct the code.

###### Planar Image Information

In image information processing, such as object detection, the two-dimensional coordinate information of pixels is crucial. Using transformers for image information processing is also one of the current research hotspots. However, how to encode the spatial positional relationships between image information is a challenge.

Calculation of Two-Dimensional Coordinate Values for Natural Language Text

In principle, we can use the newline character (\n) as the end-of-line marker, and the line number of the next character (or token in the vocabulary) automatically increments by 1 (row += 1), while the column number automatically resets to zero (col = 0).

##### Simplification of Rotary Matrix Multiplication
this is quite analogous with the linear case:  
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_block.imply.eq.matmul.to.add.position_representation.plane

##### Orthoganality of Rotary Matrix 
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_block.imply.eq.matmul.position_representation.plane

##### Long Term Decay of Rotary Matrix 
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_block.imply.eq.matmul.softmax.to.lamda.sum.plane

#### capture 3-dimention relative features
Basic Methematical Know-how  
http://www.lemma.cn/py/?module=keras.eq_matrix.imply.eq.matmul.space

##### The Necessity of Extracting Three-Dimensional Layout Information

###### Multi-Turn Interactive Dialogue

Multi-turn interactive dialogues generate a sequence number for each turn. A natural thought or common scenario is that the information from the first turn and the previous turn is often more important than that from other turns. This is because the first turn of dialogue determines the theme or scope of the entire conversation, while the previous turn, due to semantic coherence, will influence the direction of the next turn. If a single turn of dialogue itself is a two-dimensional text with newline characters, then multi-turn dialogues will become a three-dimensional text, with dimensions in the order of: dialogue turn, text line number, text column number.

###### Multi-Turn Interactive Theorem Deduction

Suppose there is an interactive mathematical theorem deduction system, with the two parties being a generative programming model (LLM) and a programming language interpreter (Python). The LLM is used to generate code, which is then executed by Python. Python then feeds back the execution results (text in LaTeX format or error messages) to the LLM. The LLM decides how to generate the next round of code based on the current output and historical context (if Python provides an error message, it should consider how to modify the previous round's code accordingly). This process continues indefinitely until the theorem is proven. In this process, the code generated by the LLM will carry row and column information, and the execution results from Python (LaTeX text or error messages) may also carry row and column information, plus the turn sequence number, will constitute a text with three-dimensional layout information.

###### [Three-Dimensional Video Information](https://arxiv.org/abs/1406.2199)

In video information processing, the three-dimensional position information of pixels is crucial. If transformers are used for video image information processing, then how to encode the spatial positional relationships between video signals is a challenge.

##### Simplification of Rotary Matrix Multiplication
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_mul.eq_block.imply.eq.matmul.to.add.position_representation.space

##### Orthoganality of Rotary Matrix 
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_mul.eq_block.imply.eq.matmul.position_representation.space

##### Long Term Decay of Rotary Matrix 
http://www.lemma.cn/py/?module=keras.eq_mul.eq_mul.eq_mul.eq_block.imply.eq.matmul.softmax.to.lamda.sum.space


# Long Text Transformers
Attention Mechanism Based on Mask Matrix

First, provide the derivation document for the original fully connected attention mechanism:

http://www.lemma.cn/py/?module=keras.matmul.softmax.to.lamda.sum.scaled_dot_product_attention

However, the fully connected attention mechanism is not suitable for the analysis of long texts. To encode information in HTML tables using a long text transformer model, a masked attention mechanism is required. The so-called masked attention mechanism involves forcibly setting some attention weights to 0, which has no impact on subsequent calculations and reduces computational costs.

The masked attention mechanism primarily includes three variants: local attention mechanism, dilated attention mechanism, and global attention mechanism. These effectively address the technical challenge of the original transformer's inability to handle long texts (3000-4000 or more character vectors).

### Local Attention Mechanism
This variant of the attention mechanism is an emulation and transfer of the ordinary convolution operator to the attention mechanism operator.

This variant refers to using the attention mechanism by considering only the attention weights within a fixed distance band-part along the diagonal direction, and setting the attention weights outside this band-part to 0.

The mask matrix is represented as: [axiom.php?symbol=BandPart](http://www.lemma.cn/py/?symbol=BandPart)

The reference derivation document for the original local attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_relu.eq_min.imply.eq.matmul.softmax.band_part_mask

The derivation document for applying relative position information encoding in the local attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_relu.eq_min.eq.eq.imply.eq.softmax.bert.position_representation.relative.band_part_mask

The derivation document for applying multi-dimensional relative distance information encoding in the local attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_relu.eq_min.eq_clip.eq_clip.eq_clip.eq_clip.imply.eq.matmul.softmax.position_representation.relative.band_part_mask.indexed

### Dilated Attention Mechanism
original paper: [sparse Transformer](https://arxiv.org/abs/1904.10509)

This variant of the attention mechanism is an emulation and transfer of the dilated convolution operator to the attention mechanism operator.

This variant refers to using the aforementioned local attention mechanism by selecting attention weights in a skip-like manner (at fixed intervals), i.e., using a dilated-band-part.

The mask matrix is represented as: [axiom.php?symbol=BandPart](http://www.lemma.cn/py/?symbol=BandPart)

The reference derivation document for the original dilated attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_max.eq_min.imply.eq.matmul.softmax.band_part_mask.dilated

The derivation document for applying relative position information encoding in the dilated attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_max.eq_min.eq_clip.eq_clip.eq_clip.eq_clip.imply.eq.softmax.bert.position_representation.relative.band_part_mask.dilated.compact

The derivation document for applying multi-dimensional relative distance information encoding in the dilated attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_max.eq_min.eq_clip.eq_clip.eq_clip.eq_clip.imply.eq.softmax.bert.position_representation.relative.band_part_mask.dilated.indexed.compact

Drawbacks:

For data without a periodic structure, like text, however, we find that the network can fail to properly route information with the strided pattern, as spatial coordinates for an element do not necessarily correlate with the positions where the element may be most relevant in the future. 

### Global Attention Mechanism
This variant refers to using the attention mechanism by considering only the attention weights at specific positions, while setting the rest of the attention weights to 0. For example, when calculating table attention weights, only the keyword character vectors in the header, the character vectors at the beginning of rows, the character vectors in the header, or the character vectors of the first characters of consecutive numbers, etc., are considered. This is the quickest method to capture long-range dependencies.

The reference derivation document for the original global attention mechanism is:
http://www.lemma.cn/py/?module=keras.eq_card.subset_cup.imply.eq.matmul.softmax.gather

The derivation document for applying relative position information encoding in the global attention mechanism is:
http://www.lemma.cn/py/?module=keras.eq_card.subset_cup.eq_clip.eq_clip.eq_clip.eq_clip.imply.eq.matmul.softmax.position_representation.relative.gather

The derivation document for applying multi-dimensional relative distance information encoding in the global attention mechanism is:

http://www.lemma.cn/py/?module=keras.eq_card.subset_cup.eq_clip.eq_clip.eq_clip.eq_clip.imply.eq.matmul.softmax.position_representation.relative.gather.indexed

### Cross Attention Mechanism

The cross attention mechanism, also known as cross attention, is primarily used for calculating the similarity between two sentences. When computing attention weights, it only considers the attention weights between the sentences and does not take into account the attention weights between individual character vectors within the sentences.

The derivation document for the cross attention mechanism, which has a computational cost that is 1/2 of the fully connected attention mechanism, where n is the length of the sentences:
http://www.lemma.cn/py/?module=keras.eq_exp.eq_exp.imply.eq.matmul.softmax.cross_attention


The derivation document for the cross attention mechanism considering diagonal attention weights, which has a computational cost of (n + 1) / (2n) compared to the fully connected attention mechanism:

http://www.lemma.cn/py/?module=keras.eq_exp.eq_exp.eq_exp.imply.eq.matmul.softmax.cross_attention

## [MegaByte](https://arxiv.org/abs/2305.07185)-Multiscale Transformer
implementation：
https://github.com/lucidrains/MEGABYTE-pytorch
mathematical proof：
http://www.lemma.cn/py/?module=keras.eq_add.eq_piece.eq.eq_add.eq.eq_softmax.imply.et.eq.mega_byte

## Generative Pre-training Transformer-GPT
https://s3-us-west-2.amazonaws.com/openai-assets/research-covers/language-unsupervised/language_understanding_paper.pdf
http://www.lemma.cn/py/?module=keras.matmul.softmax.to.lamda.div.gpt

## [FastFormer](https://arxiv.org/abs/2108.09084)

pytorch implementation:

https://github.com/wuch15/Fastformer/blob/main/Fastformer.ipynb

mathematical proof：

http://www.lemma.cn/py/?module=keras.eq.eq.imply.eq.fastformer


## Reversible Transformer
https://arxiv.org/abs/2001.04451
https://arxiv.org/abs/1509.02897


## [RWKV](https://arxiv.org/abs/2305.13048) RNN
https://huggingface.co/RWKV
mathematical proof：
http://www.lemma.cn/py/?module=keras.is_zero.is_zero.eq.eq.eq_matmul.eq_matmul.eq_matmul.eq_matmul.imply.eq.matmul.RWKV
papers related to AFT(Attention-Free Transformer)：
https://arxiv.org/abs/2105.14103
https://arxiv.org/abs/2006.16236
mathematical proof related to AFT：
http://www.lemma.cn/py/?module=keras.lamda.softmax.to.reducedSum.softmax.transformer.attention_free

## RetNet RNN
https://arxiv.org/abs/2307.08621

## LongNet
https://arxiv.org/abs/2307.02486

## Flash Attension

### [Flash Attension 1](https://arxiv.org/abs/2205.14135)
mathematical analysis:
http://www.lemma.cn/py/?module=keras/matmul/softmax/to/lamda/div/scaled_dot_product_attention
http://www.lemma.cn/py/?module=keras/matmul/softmax/to/lamda/div/gpt

the essence of flash attention is the prevention of materialization of the large attention matrix, thus saving GPU memory.


### [Flash Attension 2](https://tridao.me/publications/flash2/flash2.pdf)

https://github.com/Dao-AILab/flash-attention
https://princeton-nlp.github.io/flash-atttention-2/


#### Attention-Mask Pitfall
https://github.com/Dao-AILab/flash-attention/issues/352
https://pytorch.org/docs/master/generated/torch.nn.functional.scaled_dot_product_attention.html#torch.nn.functional.scaled_dot_product_attention
https://pytorch.org/blog/pytorch2-2/



# Bibliography
[Attention is Not All You Need: Pure Attention Loses Rank Doubly Exponentially with Depth](https://arxiv.org/abs/2103.03404)
[From Softmax to Sparsemax: A Sparse Model of Attention and Multi-Label Classification](https://arxiv.org/abs/1602.02068)
[Sparse-softmax: A Simpler and Faster Alternative Softmax Transformation](https://arxiv.org/abs/2112.12433)
[An Image is Worth 16x16 Words: Transformers for Image Recognition at Scale](https://arxiv.org/abs/2010.11929)
