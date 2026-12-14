# Liniowa granica liczby całkowań dla jądra Sry

**Wersja do niezależnego audytu.**

[Dowód analityczny po polsku](Sra_rownanie_Laxa_i_faktoryzacja.md) · [Noty, kod i certyfikaty (ZIP)](Sra_granica_liniowa_i_R100.zip)

Dowód daje $m_\alpha(r)\le C_\alpha r$ dla każdej ustalonej deformacji potęgowej $0<\alpha<1$. Jądro Sry odpowiada $\alpha=1/2$. Istnienie i wartość granicy $m_\alpha(r)/r$ pozostają otwarte.

Archiwum zawiera wcześniejsze noty, na których opiera się dowód, oraz kontrole wybranych tożsamości algebraicznych. Certyfikaty dla rzędu 100 na poziomie 180 obejmują $[0,0{,}8945]\cup[1{,}500625,\infty)$. Świadek na poziomie 179 daje $m_{1/2}(100)\ge180$. Rozstrzygnięcie równości wymaga jeszcze pokrycia środkowej luki.

Po rozpakowaniu archiwum można uruchomić kontrole lokalnej algebry i scalenia przedziałów.

```sh
python sra_round15/check_local_path_algebra.py
python sra_round15/verify_coverage.py tail_1225.log
```
