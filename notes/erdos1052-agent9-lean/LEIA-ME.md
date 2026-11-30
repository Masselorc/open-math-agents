# Erdős 1052 H2 · Agente 9 · verificação Lean

**Escopo.** O Lean verificou o recorte reconstruído do Agente 9: dadas as condições do teorema sobre o cofactor fixo, os primos (R_i,Q_i), as divisibilidades e a cadeia prima de (Q_i), a conclusão é (D=1) e o expoente (a_i) é primo para todo índice suficientemente grande. Isso não prova as hipóteses para todos os candidatos da H2 e não resolve a H2 geral.

Os oito arquivos reconstruídos compilam. O nono, `PrimitiveAdapter.lean`, obtém o primo primitivo de um teorema externo de Bang–Zsigmondy para base 2 e elimina a hipótese separada `hPrim` da montagem final. O enunciado final é `R32AgentNineCandidate.powered_source_family_conclusion_via_primitive_divisor`. As demais hipóteses matemáticas permanecem. O log registra a recompilação a partir de uma pasta de objetos vazia, com avisos tratados como erros. O comando `#print axioms` registra somente `propext`, `Classical.choice` e `Quot.sound` no teorema final; não há `sorryAx`.

## Ambiente e reprodução

- Lean **4.33.1**, binário oficial Linux x86-64, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. [Release oficial](https://github.com/leanprover/lean4/releases/tag/v4.33.1).
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Cache oficial da revisão](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/README.md).
- Dependência externa, mantida fora deste ZIP: [MatrixMortality/PrimitiveDivisor.lean no commit ba540b3](https://github.com/forever-and-ever/math/blob/ba540b3e78edf2ea6b69ee967d9c6bd602b0aaa1/MatrixMortality/PrimitiveDivisor.lean). O verificador exige SHA-256 `d58a6392dd7742a189e0bbe3bf8f428ec907069b0211869c53784933f29202eb`. O arquivo foi compilado diretamente para esta validação e não é redistribuído.
- Com Lean e Lake no PATH, e o cache da Mathlib de acordo com os imports dos arquivos, rode `bash verify.sh CAMINHO_MATHLIB CAMINHO_PRIMITIVE_DIVISOR_LEAN`. A assinatura de sucesso é `KERNEL_CLEAN_REPLAY_EXIT=0`. O log entregue tem somente o caminho local da dependência normalizado.
- `SHA256SUMS` verifica os arquivos entregues. Nenhum arquivo foi instalado no Windows. Nenhuma nota ou PR foi publicada nesta etapa de validação.
