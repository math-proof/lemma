# Reward Modeling Theses Interpretation
## [Nemotron](https://arxiv.org/abs/2410.01257)
In the paper, methods or conclusions from Skywork and RLHFlow are referenced.

### [Algorithmic Innovations](https://arxiv.org/pdf/2410.01257#page=7)
Nemotron combines regression fitting training with contrastive learning (Bradley-Terry) training methods.

#### Regression Fitting
Regression fitting refers to the process where the dataset preparation involves a question followed by an answer, and the answer is scored on a certain dimension. For example, in terms of helpfulness, the score might be 3, and in terms of harmfulness, the score might be 2. The higher the score, the better the quality of the output.

#### Contrastive Learning (Bradley-Terry)
Contrastive learning refers to the process where the dataset preparation involves a question followed by two answers, one good and one bad. The training objective is to ensure that the score of the good answer is higher than that of the bad answer.

### Model Architecture
The model architecture is a generative model that generates a probability distribution for a token within the range [0~128256].  
The score at the token_id=0 position is taken as the reward value.  


### Research Question
Can a reward model trained with contrastive learning be used as a discriminative model?

**Answer:** Use with caution, as it may not always be accurate.

**Reason:** This is related to the training method of contrastive learning. Contrastive learning focuses on increasing the score difference between high-quality and low-quality answers under the same question, but it does not guarantee that high-quality answers will always receive high scores.

**Example:**  
For instance, in determining the causal relationship between a premise and a conclusion, one approach is to treat the premise as a prompt and the conclusion as an answer. Then, analyze the reward scores to choose an appropriate threshold. Conclusions with scores above this threshold are considered valid, while those below the threshold are considered invalid.

Another approach is to treat both the premise and the conclusion together as a prompt, and treat the true/false judgment itself as the answer. Then, analyze the reward scores to avoid directly analyzing the absolute level of the reward scores. Instead, focus on the relative difference between the scores of the two answers.

- If the score for "Yes" is higher than the score for "No," the conclusion is considered valid.  
- If the score for "Yes" is lower than the score for "No," the conclusion is considered invalid.

Experiments show that the second judgment method is significantly more accurate than the first one.

## [Skywork](https://arxiv.org/abs/2410.18451)
The paper references methods or conclusions from RLHFlow.

### Model Architecture
The model is a regression model, specifically a SequenceClassification model with `num_labels=1`, which outputs a regression value as the reward.

### Reward Model Type  
Discriminative Reward Model

#### Discriminative Reward Model
Discriminative models, also known as Discriminative Models, typically employ Bradley Terry (BT) contrastive learning to train reward models.

**The Paper States:**  
"However, their performance in reward modeling tasks often lags behind discriminative models, as they are not specifically optimized to rank or select between pairwise comparisons."

**In Reality:**  
This is not entirely accurate, especially when it comes to intent recognition. Generative contrastive reward models often perform better than discriminative reward models. This is because, before making a judgment, the generative model can incorporate Chain of Thought (COT) reasoning step by step, leading to more accurate judgments.

#### Generative Reward Model
Generative reward models can be divided into two scenarios:

1. **Generative Scoring Model**  
   A generative large model is used to score a question-answer pair, outputting a score value between 0 and 5.

2. **Generative Contrastive Model**  
   A generative large model is used to analyze a question with two answers, outputting a binary judgment: which of the two answers is better?

3. **Generative COT-critic Model**
   see the technique of [Rejection Sampling and Supervised Fine-Tuning](https://arxiv.org/pdf/2501.12948#page=10) used in distillation of sft data

## [RLHFlow](https://arxiv.org/abs/2406.12845)

### Algorithmic Innovations
The approach incorporates the Mixture of Experts (MoE) concept by introducing a Gating Network into contrastive learning. This allows the final scoring to not only consider the encoded word vector at the end of the answer but also the word vector at the end of the prompt. In contrast, traditional reward models only consider the word vector at the end of the answer during scoring.

### Experimental Findings
Under the same parameter scale, the reward model with the MoE architecture, which takes into account the information from the prompt itself, provides more accurate scoring for the answer! In contrast, the reward model with a linear regression architecture, which only utilizes the information from the last word vector of the answer as the basis for scoring, exhibits comparatively lower intent recognition capability.

## Comparison of Reward Testing
In the table below, **RLHFlow-continue** denotes the reward model that is fine-tuned using [Megatron-LoRA](patch/megatron/lora.py) technique on top of the RLHFlow model weights.


| task | RLHFlow | Skywork | Nemotron |  **RLHFlow-continue** | size | description |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| citation hallucination |[96.7](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22hallucination%22)|[**96.8↑**](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=Skywork&limit=1000&source=%22hallucination%22)|95.1|97.4|1000|Generate a random reference number to disrupt the original correct reference number, thereby creating erroneous data|
| codon relation extraction |[99.6](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22codon:)|[**99.8↑**](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=Skywork&limit=1000&source=%22codon:)|99.5|99.7|1000|For table entity relationships, randomly shuffle the entity relationships to disrupt the original correct relationships, thereby generating erroneous data|
| question translation |[**99.8↑**](http://localhost/label/query.php?from%5Bcorpus%5D=reward&where%5Band%5D%5B0%5D%5Bregexp%5D%5B0%5D=source&where%5Band%5D%5B0%5D%5Bregexp%5D%5B1%5D=%22translation%22.*%22pharm-0.9%22&where%5Band%5D%5B1%5D%5Bregexp%5D%5B0%5D=label&where%5Band%5D%5B1%5D%5Bregexp%5D%5B1%5D=task&limit=1000&kwargs%5Btorch%5D=RLHFlow&kwargs%5Bsimplify%5D=1)|[94.7](http://localhost/label/query.php?from%5Bcorpus%5D=reward&where%5Band%5D%5B0%5D%5Bregexp%5D%5B0%5D=source&where%5Band%5D%5B0%5D%5Bregexp%5D%5B1%5D=%22translation%22.*%22pharm-0.9%22&where%5Band%5D%5B1%5D%5Bregexp%5D%5B0%5D=label&where%5Band%5D%5B1%5D%5Bregexp%5D%5B1%5D=task&limit=1000&kwargs%5Btorch%5D=Skywork&kwargs%5Bsimplify%5D=1)|98.5|98.8|1000|To translate a question, provide the correct answer without addressing the question itself, and offer an incorrect answer that responds to the question without translating it|
| qa classification |[**75.1↑**](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22qatype%22) | [45.9](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=Skywork&limit=1000&source=%22qatype%22) | 65.6 |82.5| 1000| Testing the intent classification capability for question-and-answer (QA). | 
| fluency | [97.8](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22fluency%22) | [95.5](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=Skywork&limit=1000&source=%22fluency%22) |**98.4↑**|99.8| 1000| Testing the semantic coherence of an answer by randomly duplicating, deleting, or replacing words in the correct answer to create an incoherent erroneous statement | 
| sentiment analysis| [82.8](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22sentiment:) | [84.6](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=Skywork&limit=1000&source=%22sentiment:) | **88↑**|86.3| 1000 | To answer a multiple-choice question, select the option that conveys the most positive sentiment from the four available choices | 
| Arithmetics | [**95.3**↑](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000&source=%22arithmetics%22)| [92.6](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22arithmetics%22) |64.3|95.6|1000|Testing the ability to perform basic arithmetic operations (addition, subtraction, multiplication, division) using any two three-digit numbers.|
| puzzle 24 |[**55.8**↑](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000&source=%22puzzle_24%22)|[48.9](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22puzzle_24%22)|50|52.5|1000|Testing the ability to solve the 24-point math game, which involves performing mixed arithmetic operations (addition, subtraction, multiplication, division) at a difficulty level suitable for fourth-grade elementary school students|
| prime factorization |[82.3](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22prime_factors%22) |[**85.2↑**](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22prime_factors%22)|82.8|84.7|1000|Prime factorization problem (within 10,000).|
| Chinese word segmentation| [77.6](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000&source=%22segment%22)|[**78.1**↑](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22segment%22)| 58.7 |84.8 |1000 | Chinese word segmentation for a given Chinese sentence| 
| Japanese word segmentation| __|__| __ || 1000 | Japanese word segmentation for a given Japanese sentence |
| character counting|[**56.5↑**](http://localhost/label/query.php?training=62&from%5Bcorpus%5D=reward&kwargs%5Btorch%5D=RLHFlow&limit=1000&source=%22count_characters%22)|[54](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22count_characters%22)|52|60.5|1000|Testing the number of letters in a specific English word.|
| word counting |[**53**↑](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000&source=%22count_words%22)|[50.6](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22count_words%22)|48.9|53.2|1000|Testing the number of English words in a specific English sentence.|
| leading letter counting |[64.2](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000&source=%22count_starting_letters%22)|[61](http://localhost/label/query.php?training=62&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000&source=%22count_starting_letters%22)|**66.6↑**|59.4|1000|Testing the number of occurrences of a specific initial letter in an English sentence|
| part of speech |__|__|__||1000|determine the part of speech of a given Chiense sentence|
| syntax analysis |__|__|__||1000|perform syntax analysis for a given Chiense sentence| 
| chemical named entity recognition |__|__|__||1000|chemical named entity recognition | 
| Chinese text classification |__|__|__||1000|general Chinese text classification|  
| paraphrase identification |__|__|__||1000|General identification of synonymous sentences in both Chinese and English|
| human labelled test |[91](http://localhost/label/query.php?training=0&from[corpus]=reward&kwargs[torch]=RLHFlow&limit=1000)|[89](http://localhost/label/query.php?training=0&from[corpus]=reward&kwargs[torch]=Skywork&limit=1000)|**93.4↑**|92.5|3242|An artificial test set encompassing various types of questions, primarily focusing on data preferred by GPT-4o and vertical domain business data|



## Data Cleaning
An ancient proverb states: `兼听则明，偏信则暗` ("Listening to both sides will enlighten you; trusting only one side will obscure you"). This emphasizes the importance of hearing multiple perspectives. This section discusses how to calculate the accuracy of dataset labeling after using a pipeline approach with 4 to 6 different reward models (e.g., sequentially using RLHFlow, Skywork, Nemotron, self-developed llama2, self-developed llama3, and gpt-4 generative reward models). The question arises: Is the effect of dataset processing with multiple reward models necessarily better than using a single reward model?

### **Assumptions:**  
1. The accuracy of the original data labeling is 50%.  
2. The total amount of original data consists of 10,000 samples, with 5,000 correctly labeled and 5,000 incorrectly labeled.  
3. Each reward model has an accuracy of 0.7, with a True Positive Rate (TPR) of 0.7 and a True Negative Rate (TNR) of 0.7 (False Negative Rate (FNR) is 0.3).

### **Inference**  
After 4 rounds of data cleaning, the change in the accuracy of dataset labeling is as follows:

| Dataset Status   | Correct Labels | Incorrect Labels | Label Accuracy | Data Remaining | Data Reduction |
|------------------|----------------|------------------|----------------|----------------|----------------|
| Original Dataset | 5000           | 5000             | 50%            | 10000          |                |
| 1st Data Sifting | 3500           | 1500             | 70%            | 5000           | 5000（50%）    |
| 2nd Data Sifting | 2450           | 450              | 84.5%          | 2900           | 2100（42%）    |
| 3rd Data Sifting | 1715           | 135              | 92.7%          | 1850           | 1050（36.2%）  |
| 4th Data Sifting | 1200.5         | 40.5             | 96.7%          | 1241           | 609 （32.9%）  |


### **General Case**  
The generalized conclusion is:

**Assumption:** The sum of the True Positive Rate (TPR) and True Negative Rate (TNR) of a binary classification model is greater than 1.

**[Inference](http://www.lemma.cn/lean/?module=Rat.GtDiv_Add_MulSubS1.of.And.And.Add.gt.One):** Using this binary classification model for data filtering will necessarily increase the expected accuracy of dataset labeling.

How to Ensure the Sum of True Positive Rate and True Negative Rate is Greater Than 1:
One testing method to ensure this is to maintain an equal number of positive and negative samples during testing.

**Assumption:** In the binary classification test set, the total number of positive samples is equal to the total number of negative samples, and the accuracy of the binary classification model is greater than 0.5.

**[Inference](http://www.lemma.cn/lean/?module=Rat/AddDivS/gt/One/of/EqAddS/DivAddS/gt/Div1%272):** The sum of the True Positive Rate (TPR) and True Negative Rate (TNR) of the binary classification model is greater than 1.

Relationship Between the Accuracy of a Binary Classification Model and Its True Positive Rate and True Negative Rate:

**[Inference](http://www.lemma.cn/lean/?module=Rat/MulSubS_Div/le/Zero/of/Mul/gt/Zero):** The accuracy of the binary classification model lies between the True Positive Rate (TPR) and True Negative Rate (TNR).

## Defect of Outcome Rewards
### **[Condorcet Paradox](https://en.wikipedia.org/wiki/Condorcet_paradox)**
consider the cases that might appear in [Social Choice Theory](https://arxiv.org/pdf/2401.04056#page=3) :  
1, Answer A is more preferable than Answer B  
2, Answer B is more preferable than Answer C  
does it necessarily imply:  
Answer A is more preferable than Answer C  

the surprising theory shows that it is not definitely so since the answer preference is not a [partial order](https://en.wikipedia.org/wiki/Partially_ordered_set), nor a [monotonous and transitive relationship](https://arxiv.org/pdf/2405.00675#page=2). This kind of [intransitivity](https://en.wikipedia.org/wiki/Intransitivity#Occurrences_in_preferences) also occurs in consumer's preferences.
