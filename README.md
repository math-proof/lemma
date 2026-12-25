# Purpose of this project
This is Lean4 machine learning project (related to Torch, SymPy and [KaTeX](https://github.com/KaTeX/KaTeX)).

The main objectives of this project are formalizing in Lean4:

* **machine learning framework Torch**
  The commonly used Torch operators:  
  - `sum`, `mean`, `prod`, `select`, `max`, `min`, `argmax`, `argmin`
  - `permute`, `transpose`
  - `repeat`, `resize`, `reshape`, `unsqueeze`, `hstack`
  - `einsum`, `tensordot`, `matmul`, `bmm`
  - `softmax`, `exp`, `log`, `sigmoid`, `sin`, `cos`, `cot`, `tan`, `det`
  - `item`

* **symbolic mathematics from SymPy**
  The commonly used SymPy operators:  
  - `Range`, `Complex.Sign`
  - `descFactorial`(FallingFactorial), `ascFactorial`(RisingFactorial)
  - `Expectation`, `Probability`, `JointRandomSymbol`

* **mathematical foundations of reinforcement learning**
  This part is based on the reference book [*Mathematical Foundation of Reinforcement Learning*](https://github.com/MathFoundationRL/Book-Mathematical-Foundation-of-Reinforcement-Learning):
  - [Markov Decision Process](Lemma/Random/All_IndepJointFun/All_Indep_Fun/All_Measurable/All_Measurable.lean)
  - [Bellman Equation](Lemma/Random/MEq_Expect_Cond/et/MEq_Expect_CondAdd_Mul/et/MEq_Expect_CondAdd_Mul/MEq_Expect_CondDotPow_IdGet_SliceAdd_1/All_Eq_Expect_CondDotPow_IdGet_Slice/All_Eq_Expect_CondDotPow_IdGet_Slice/LtGetSup_Abs_Infty/All_Measurable/In_Ico01.lean)
  - [Policy Gradient Theorem](Lemma/Random/All_Eq_Sum_FderivRealFun_LogProb_CondAv_Sv/All_DifferentiableAtRealFun_Prob_CondSv/All_Lt0Prob_JointGetS/All_EqProbS_CondSvAdd_AndSv_Av/All_EqProbS_Sv/All_CondIndep_JointGetS/All_CondIndep_JointGetS/All_Measurable/All_Measurable.lean)


It also facilitates reading by visualizing Lean4 code with KaTeX. 
This feature converts one-dimensional Lean code into rainbow-colored KaTeX-rendered mathematical formulas. Over **240,000 theorems from Mathlib** have been visualized in KaTeX format, for example:
  [http://www.lemma.cn/lean/?mathlib=Finset.*sum](http://www.lemma.cn/lean/?mathlib=Finset.*sum)
  (You can use any regular expression to search.)

## quick start
```bash
git clone https://github.com/math-proof/lemma.git
cd lemma
# suppose you have installed lean already
lake clean
lake build
node scripts/run.js
```

# install
## lean
### build from binary
check https://github.com/leanprover/lean4/tags to see the available installer for your system.  
for linux
```sh
# suppose ~/github is your working directory and the binary installer file is copied here.
cd ~/github
versionNumber=$(sed 's/.*v//' lean-toolchain)
# prepare zstd
# Ubuntu/Debian
sudo apt install zstd
# CentOS/RHEL
sudo yum install zstd

tar -I zstd -xf lean-$versionNumber-linux.tar.zst
# tar --use-compress-program=zstd -xvf lean-$versionNumber-linux.tar.zst
echo 'export PATH="$PATH:~/github/lean-$versionNumber-linux/bin"' >> ~/.bashrc
source ~/.bashrc
```

## elan
check https://github.com/leanprover/elan/tags to see available installer for your system.  
for linux:  
```bash
# suppose ~/github is your working directory
cd ~/github
wget https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz
tar -xzf elan-x86_64-unknown-linux-gnu.tar.gz
# ./elan-init -y --default-toolchain stable
# skipping the stable default-toolchain installation
./elan-init -y
# check environment settings, or restart your terminal
cat ~/.bashrc
cat ~/.bash_profile
cat ~/.profile
elan toolchain link v$versionNumber ~/github/lean-$versionNumber-linux
elan default v$versionNumber
elan show

lake --version
lean --version
elan --version
# update elan using command
elan self update
```

### install lean using elan
in linux, this is not suggested due to slow network.
```sh
elan toolchain install stable
elan default stable
```
in windows (https://github.com/PowerShell/PowerShell/releases/download/v7.5.3/PowerShell-7.5.3-win-x64.msi)
```ps1
elan default leanprover/lean4:v$versionNumber
# install a particular version
elan toolchain install leanprover/lean4:$versionNumber
```

# trouble-shooting for VSCode

## Error loading webview

Error: Could not register service worker: InvalidStateError: Failed to register a ServiceWorker: The document is in an invalid state..

### solution
Clear VSCode's Cache: If some cached data is causing the error, clearing the cache might help.

Remove cache directories:
- [ ] On Windows: C:\Users\<YourUsername>\AppData\Roaming\Code
- [ ] On Mac: ~/Library/Application Support/Code
- [ ] On Linux: ~/.config/Code

Be cautious with this step as it will reset some settings and extensions might need re-installation.

## Network Issue when installing from github
solutions:
- [ ] install Lean4 extension in VSCode
- [ ] find a linux machine that can use lean4 with no problem, and then scp -r ~/.elan yourName@TargetIPAddress:
- [ ] echo 'export PATH="$HOME/.elan/bin:$PATH"' >> ~/.profile on the Target machine
- [ ] scp -r yourLeanProject yourName@TargetIPAddress:targetFolder/
Now you can work on yourLeanProject on your Target machine with no trouble.

# related resources
## paper to read
```
https://github.com/leanprover-community/physlib
https://arxiv.org/abs/2511.03618
https://github.com/ShangtongZhang/rl-theory-in-lean
https://lean-lang.org/doc/reference/latest/
https://zhuanlan.zhihu.com/p/695704489
https://github.com/Goedel-LM/Goedel-Prover
https://github.com/deepseek-ai/DeepSeek-Prover-V1.5
https://arxiv.org/abs/2408.08152v1
https://arxiv.org/abs/2502.03438
https://aclanthology.org/2024.emnlp-main.667
https://github.com/leanprover-community/repl
https://leanprover-community.github.io/mathlib4_docs/index.html
https://arxiv.org/abs/2504.06122
https://mml-book.github.io/book/mml-book.pdf
https://mml-book.github.io/
https://help.aliyun.com/zh/model-studio/what-is-model-studio
https://arxiv.org/abs/2504.11354
https://teorth.github.io/analysis/
https://arxiv.org/abs/2505.23754
https://www.arxiv.org/abs/2507.15855
https://github.com/MathFoundationRL/Book-Mathematical-Foundation-of-Reinforcement-Learning
https://arxiv.org/abs/2310.05328
[LEAN-GitHub: Compiling GitHub LEAN repositories for a versatile LEAN prover](https://arxiv.org/abs/2407.17227)
https://github.com/lean-dojo/TorchLean
```
## famous projects
https://github.com/anthropics/fermats-last-theorem (https://www.anthropic.com/research/formalizing-fermats-last-theorem)
https://github.com/ImperialCollegeLondon/FLT
https://github.com/or4nge19/NeuralNetworks  
https://github.com/mkaratarakis/HopfieldNet  
https://github.com/pitmonticone/LeanProject  
https://github.com/stanford-centaur/pypantograph  
https://github.com/facebookresearch/atlas-lean (ATLAS: LLM-autoformalized undergraduate/graduate textbook library, https://arxiv.org/abs/2605.29955, visualizer https://rammalahmad.github.io/atlas/)  
https://github.com/facebookresearch/algebraic-combinatorics (full formalization of Grinberg's Algebraic Combinatorics textbook, https://arxiv.org/abs/2604.03071)  

## lean-web
https://live.lean-lang.org/
https://github.com/leanprover-community/lean4web/blob/main/doc/Usage.md
https://www.leanprover.cn/projects/lean4web/
https://github.com/hhu-adam/lean4web-tools
https://github.com/leanprover-community/lean4web

Instructions for AI coding agents are in [AGENTS.md](AGENTS.md).
