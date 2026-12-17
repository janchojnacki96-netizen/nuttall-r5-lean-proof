# Alfa LXII · kiedy współczynnik pełnej theta nie jest granicą

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Jedyny kontakt](ALFA_LX.md) · [Dolna granica](ALFA_LXI.md) · [Testy](check_alfa_lx_lxii.py)

**Projekt twierdzenia.** Dla nieskończonego szeregu z [XXXV §1](ALFA_XXXV.md), po usunięciu zerowych wielomianów, niech $0<k<1/2$ będzie ustalone, $u_j=\log(a_j/a_1)$, a $E_r,\sigma_k$ będą jak w LXI. Przyjmujemy oszacowania macierzowe XLIV i część konturową z LIII oraz LXI §1. Wtedy

$$
 E_r\longrightarrow\mathcal C(k)\quad\Longrightarrow\quad
 \frac{u_{j+1}}{u_j}\longrightarrow1 .
\tag{62.1}
$$

Jeżeli (61.1) zachodzi dla wszystkich dostatecznie dużych $j$, mamy równoważność oraz zawsze $\limsup E_r=\mathcal C(k)$ przez [LXI](ALFA_LXI.md). W tej klasie brak warunku po prawej wyklucza **każdą** granicę $E_r$. Dla samej konieczności nie zakładamy dolnych ograniczeń na odstępy ani na wielkość wielomianów.

## 1. Brak wagi w pobliżu maksimum

Przyjmijmy, że na podciągu całkowitych $r\to\infty$ istnieje stałe $\eta>0$ takie, że
$$
 \inf_j |u_j/\log r-\sigma_k|\ge\eta .
\tag{62.2}
$$
Na tym podciągu $\limsup E_r<\mathcal C(k)$. Dowodzimy tego przez sprzeczność, aby nie potrzebować jawnego jednostajnego zapasu dla wszystkich czasów.

Gdyby dla każdego małego $\delta>0$ dowolnie daleko na podciągu zawodziła wystarczalność poziomu
$$
 m=\left\lceil2r+\frac{2r}{k\log r}(\mathcal C(k)-\delta)\right\rceil,
$$
wybralibyśmy ciąg takich niepowodzeń z $\delta\downarrow0$. Wtedy $q=m/2\sim r$. Jak w XLIV §1 z ciągłości i dodatniości na ogonie dostajemy zera, $p\le r$. Po usunięciu małych rozmiarów i ogona z XXXIV–XXXV zostaje $s=1-p/q\asymp1/\log q$. Przypadek $\theta\to1$ wyklucza ten sam argument z XXXVIII §4. Po przejściu do podciągu $\theta\to\theta_\infty<1$ i $C=kLs\to C_\infty\ge\mathcal C(k)$. Zapas (44.2) pozostaje ścisły przez LX.

Jeśli $C_\infty>\mathcal C(k)$ lub $\theta_\infty>0$, to (44.3) jest ścisłe na każdym zwartym przedziale $0<X<1$. W drugim przypadku używamy $R(v,\theta_\infty)<R(v,0)$ dla każdego $v>0$ przez ścisłość w LII §1. Można więc zastosować XLIV §§2–5. Pozostaje $\theta_\infty=0$ i $C_\infty=\mathcal C(k)$.

Wtedy jedynym kontaktem jest $X_k=1-\tanh v_k$ z [LX](ALFA_LX.md). Bierzemy $I_0$ tak małe, by $|1-X^k-\sigma_k|<\eta/3$ na jego domknięciu. Dla $X_j\in I_0$ musiałoby zachodzić
$$
 \frac{u_j}{\log r}=\frac{L}{\log r}\left[1-(\theta+(1-\theta)X_j)^k\right],
$$
co jest niemożliwe przez (62.2). W LIII oraz LXI §1 pozostaje wyłącznie błąd $O(e^{-c q\varepsilon})$. W tym użyciu dopuszczamy $\theta\to0$, w tym $\theta=0$. Rzeczywisty odcinek $[0,X_m]$ używa tylko wartości na półosi. Wszystkie deformacje w $x$ są nad $\Re x\ge X_m/2>0$. Na środkowym przedziale $\theta+(1-\theta)U$ jest oddzielone od zera, a wymagane pochodne i ostre zapasy są jednostajne. Nie potrzeba żadnego różniczkowania $f$ w zerze. Zatem jak w XLIV §5 iloraz wyznaczników dąży do 1. To wyklucza także ostatni ciąg zer i dowodzi ścisłej straty.

Jeżeli $u_{j+1}\ge(1+\delta_0)u_j$ nieskończenie często, wybieramy dla tych $j$
$$
 r_j=\left\lfloor\exp\left((1+\delta_0/2)u_j/\sigma_k\right)\right\rfloor .
$$
Dla dużych $j$ mamy (62.2) np. z $\eta=\sigma_k\delta_0/(4+2\delta_0)$. Otrzymujemy (62.1).

## 2. Przykłady

- **Potęgi.** Przy $a_j=a_1 j^\nu$ i $\nu\ge 2\sigma_k$ odstęp sąsiednich $u_j$ jest porównywalny z $e^{-u_j/\nu}$. Jeżeli obowiązuje warunek wielkości z (61.1), wynik jest taki sam jak dla pełnej theta. Dla $k=1/4$ próg $2\sigma_k$ wynosi około $0.87633$. Każde $\nu\ge2$ wystarcza jednocześnie w sensie klasy dla wszystkich ustalonych $k\in(0,1/2)$.
- **Wykładniczo rosnące wagi.** Przy $u_j=c(j-1)^\alpha$, $c,\alpha>0$, mamy iloraz dążący do 1 i odstęp rzędu $j^{\alpha-1}$. Ta sama konkluzja obowiązuje przy powyższym warunku na współczynniki, nawet gdy $a_{j+1}/a_j\to\infty$.
- **Brak granicy poprawki.** Niech $a_1=1$, $a_{j+1}=\exp(2^j)$ dla $j\ge1$ i
$$
 f(t)=\sum_{j\ge1}\exp(-a_j e^{t^k}).
$$
  Wszystkie wielomiany są równe 1, szereg jest dodatni i spełnia XXXV. Pochodna po $v=t^k$ w zerze wynosi $-\sum_j a_j e^{-a_j}<0$, więc (35.2) zachodzi. Mamy $m_f(r)/r\to2$ przez XXXV, lecz $u_{j+1}/u_j=2$ dla $j\ge2$. Przez (61.2) i (62.1) mamy
$$
 \liminf E_r<\limsup E_r=\mathcal C(k).
\tag{62.3}
$$
  Tym samym istnienie współczynnika liniowego nie gwarantuje istnienia współczynnika poprawki. Nie wyznaczamy tutaj dokładnego liminf.

**Co zostało.** Nie znamy pełnej charakterystyki dla grup wag węższych od skali (61.1) ani dla bardzo małych amplitud. Brak wagi i anulowanie się kilku wag to różne mechanizmy. Wyniki (61.2), (62.1) i (62.3) wymagają weryfikacji argumentu konturowego, w szczególności jego zgodności z XX.2 i XXIII.
