# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 978 on Infinitely Many Squarefree Values of Fourth Powers Plus Two

## Original statement

    Does $n^4 + 2$ take infinitely many distinct squarefree values as $n$ ranges over the nonnegative integers?

## Source or original work

    Paul Erdős, Some Recent Advances and Current Problems in Number Theory, Lectures on Modern Mathematics, vol. III, Wiley, 1965, printed p. 219, final sentence of the paragraph on power-free polynomial values.

## Definitions and assumptions

    A positive integer is squarefree if no square $p^2$ of a prime $p$ divides it.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 219 (PDF page 25), final sentence of the paragraph discussing power-free polynomial values, above the paragraph on exponential and factorial sequences.

Erdős asked whether the quartic takes infinitely many squarefree values. Theorem 1.1 and its application on page 3 of the September 2026 preprint by OpenAI give positive density for this quartic. The companion Lean development formalizes the general density theorem.

Previous manuscript commit: `bacb841ed93c7f1980bd367b43717d4b42c2d987`

## 中文题名

厄尔德什第 978 题中的四次幂加二能否取无穷多个无平方因子值

## 中文题面

当 $n$ 遍历非负整数时，$n^4 + 2$ 是否取到无穷多个不同的无平方因子值？

## 中文假设

如果任何素数 $p$ 的平方 $p^2$ 都不整除一个正整数，就称这个正整数无平方因子。

## 中文来源说明

Paul Erdős（保罗·厄尔德什），《数论的近期进展与当前问题》，《现代数学讲义》第三卷，Wiley，1965 年，印本第 219 页讨论多项式无高次幂因子值的一段末句。
