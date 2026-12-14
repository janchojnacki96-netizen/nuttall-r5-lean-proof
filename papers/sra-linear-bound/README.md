# Liniowa granica liczby całkowań dla jądra Sry

**Oba dowody są wersjami roboczymi do niezależnego audytu.**

## Dolna granica dla jądra Sry

[Dowód po polsku (PDF, 14 stron)](Sra_theta_modul.pdf) · [Źródło (Markdown)](Sra_theta_modul.md) · [Noty, kod i wyniki (ZIP)](Sra_theta_modul.zip)

Dla $S(t)=\Phi(\sqrt{t})$ proponowany dowód wykorzystuje rozdzielenie częstotliwości $m^2$ w szeregu theta oraz krzywiznę brzegu obszaru analityczności. Pozwala wybrać duży minor główny macierzy pochodnych w zerze. Indeksy mogą mieć luki. Po rozszerzeniu eliminacji na takie minory otrzymujemy

$
m_{\rm Sra}(r)\ge 2r-O\left(\frac{r}{\log\log r}\right),
\qquad \liminf_{r\to\infty}\frac{m_{\rm Sra}(r)}r\ge 2.
$

Argument nie zakłada RH. Do ustalenia granicy równej 2 potrzebna jest jeszcze odpowiednia granica górna. Dowód czeka na niezależną weryfikację i nie był formalizowany w Lean.

### Kontrole etapu 35

Skrypty wymagają Pythona 3 oraz pakietów SymPy, NumPy i SciPy. Polecenia można uruchomić w tym katalogu lub po rozpakowaniu nowego archiwum.

```sh
python3 sra_round35/minors.py
python3 sra_round35/gauge.py
python3 sra_round35/spectrum.py
```

Pierwsze dwa skrypty sprawdzają dokładne tożsamości na małych przykładach. Ostatni wykonuje pomocniczą kwadraturę zmiennoprzecinkową i zapisuje [wyniki w CSV](sra_round35/spectrum.csv). Te testy nie rozstrzygają wniosku asymptotycznego.

## Liniowa granica górna dla deformacji potęgowych

[Dowód analityczny po polsku](Sra_rownanie_Laxa_i_faktoryzacja.md) · [Noty, kod i certyfikaty (ZIP)](Sra_granica_liniowa_i_R100.zip)

Dowód daje $m_\alpha(r)\le C_\alpha r$ dla każdej ustalonej deformacji potęgowej $0<\alpha<1$. Jądro Sry odpowiada $\alpha=1/2$. Istnienie i wartość granicy $m_\alpha(r)/r$ pozostają otwarte.

Archiwum zawiera wcześniejsze noty, na których opiera się dowód, oraz kontrole wybranych tożsamości algebraicznych. Certyfikaty dla rzędu 100 na poziomie 180 obejmują $[0,0{,}8945]\cup[1{,}500625,\infty)$. Świadek na poziomie 179 daje $m_{1/2}(100)\ge180$. Rozstrzygnięcie równości wymaga jeszcze pokrycia środkowej luki.

Po rozpakowaniu archiwum można uruchomić kontrole lokalnej algebry i scalenia przedziałów.

```sh
python sra_round15/check_local_path_algebra.py
python sra_round15/verify_coverage.py tail_1225.log
```
