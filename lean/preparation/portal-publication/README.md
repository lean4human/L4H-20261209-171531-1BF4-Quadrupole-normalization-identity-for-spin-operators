# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Quadrupole normalization identity for spin operators

## Original statement

    Let $J_x,J_y,J_z$ be Hermitian complex $n\times n$ matrices ($n\in\mathbb N$) with $[J_x,J_y]=iJ_z$, $[J_y,J_z]=iJ_x$, $[J_z,J_x]=iJ_y$ (equivalently $[J_a,J_b]=i\sum_c\epsilon_{abc}J_c$) and $\sum_aJ_a^2=C\mathbf 1$ for a real $C$. Set $S_{ab}=(J_aJ_b+J_bJ_a)/2$ and $Q_{ab}=S_{ab}-(C/3)\delta_{ab}\mathbf 1$. Then $\sum_{a,b}Q_{ab}^2=\frac{C(4C-3)}{6}\,\mathbf 1$.

## Source or original work

    Mathesis: denis-lacaille-martin-serrano-ensastiga-2026-anticoherence-trace-distance, version 4.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23884884-refuting-the-trace-distance-case-of-axiom-t4-of-denis-lacaille-martin-and/blob/86476f9b2adb7dfd75965d90dd97a7bde9c880de/versions/v4/manuscript/anticoherence-note/note.tex
    Statement location: quote_1: bytes 5033..5166 sha256 ad444aeab70b952913f451302562b2e8b174418076217f57b8e97d5c7cf4f6d5; quote_2: bytes 4669..4788 sha256 368916fe311c98dc7956e9f6fef9540d48e2419450a38b805adf659a7eb0cc08
    Mathesis target: mathesis-papers/10.5281-zenodo.23884884-refuting-the-trace-distance-case-of-axiom-t4-of-denis-lacaille-martin-and/direct-8789e6df1ee314476f9468ac
    Source SHA-256: a1a8ce59025f1aae5647ac478ca77d4937f808dd35814cc4d5af75e273119096
    Target SHA-256: ace6fbeda6da871c6ceb5281bb9510244c41a6d760fb64bc2f28aee70e60dd04
    Public package SHA-256: 0692c9765e6445ce40df812e09d67a37c38ecf35af8e9776137c77596123ccc5

## Definitions and assumptions

    definitions: $S_{ab}=(J_aJ_b+J_bJ_a)/2$, $Q_{ab}=S_{ab}-(C/3)\delta_{ab}\mathbf 1$ for $a,b\in\{x,y,z\}$. 'Spin operators with Casimir $C$': Hermitian $J_x,J_y,J_z$ with $[J_a,J_b]=i\sum_c\epsilon_{abc}J_c$ and $\sum_aJ_a^2=C\mathbf 1$.
    
    domains: $n\in\mathbb N$, $J_a$ complex $n\times n$ matrices, $C\in\mathbb R$.
    
    quantifiers: For all $n$, all triples $J$ and all $C$ satisfying the hypotheses.
    
    assumptions: $J_a$ Hermitian; $[J_x,J_y]=iJ_z$, $[J_y,J_z]=iJ_x$, $[J_z,J_x]=iJ_y$ (equivalent to the $\epsilon$ form); $\sum_aJ_a^2=C\mathbf 1$.
    
    boundaries: Includes $n=0$ and the trivial rep $C=0$; for spin 1/2 ($C=3/4$) both sides vanish.
    
    nonvacuity: The spin-four matrices of Eq. (spin) satisfy the hypotheses with $C=20$ (source), giving $\sum Q_{ab}^2=(770/3)\mathbf 1$.
    
    prerequisites: Commutation relations, the double-commutator identity $\sum_aJ_aJ_bJ_a=(C-1)J_b$.
