# Alfa CXL · dokładny przedział oscylacji i częstości

17 grudnia 2026 · [Trzy przykłady](ALFA_CXXXVIII.md) · [Profil](ALFA_CXXXIX.md) · [Test](check_alfa_cxl.py) · [Plan](STATUS.md#kolejnosc)

**Wniosek z projektu (139.1).** Wracamy do CXXXVIII §3 przy $k=1/4$. Współczynniki są dowolnych znaków i mają moduł $e^{-n}$ dla $n_j=2^{2^j}$ oraz $e^{-n^2}$ poza tym podciągiem. Wagi mają postać $n^{1/3}$. Otrzymujemy
$$
 \boxed{\liminf E_r=c_2=R_{1/4}(1/6),\qquad
 \limsup E_r=c_1=R_{1/4}(1/3).}\tag{140.1}
$$
Wartości przybliżone to $0{,}2396934945$ i $0{,}2637055193$. Wszystkie wartości pośrednie są granicami podciągów.

## 1. Wzór w jednym przedziale

Lista $D$ z CXXXIX to wszystkie zwykłe indeksy. Ma $\Gamma_D=6$, ilorazy kolejnych logarytmów dążą do 1 również po usunięciu $n_j$, a (134.1)–(134.2) wynikają z CXXXVIII §1 i $s=1/6$. Na liście $L$ stosunek położeń jest równy 2. Dla $n_j\le r<n_{j+1}$ połóżmy
$$
 L_j=\log n_j,\qquad T=\log r,\qquad x=\frac{L_j}{3T}\in(1/6,1/3].
$$
Każdy wcześniejszy specjalny indeks ma położenie co najwyżej $1/6$, więc próg nie większy od $c_2$. Każdy późniejszy ma koszt co najmniej $n_{j+1}>r$, a zatem $kTD/(2r)> \pi/2$ dla dużych $j$. Nie może podwyższyć maksimum. Z (139.1) mamy **jednostajnie na całym przedziale**
$$
 E_r=\max\left\{c_2,\ R_{1/4}(x)-\frac{T n_j}{8r v_x}\right\}+o(1).
 \tag{140.2}
$$
Przy $r=n_j$ drugi próg spada poniżej pierwszego. Przy $r=\lfloor n_j L_j^2\rfloor$ koszt znormalizowany dąży do zera, $x\to1/3$. To daje (140.1). Przy $r=\lfloor n_j^a\rfloor$, $1<a<2$, mamy $E_r\to R_{1/4}(1/(3a))$. Ciągłość i ścisła monotoniczność z LX dają cały przedział granic częściowych.

## 2. Pierwsza zmiana skali po pojawieniu się nowego składnika

Przy $r=\lfloor\lambda n_j L_j\rfloor$, $0<\lambda<\infty$, otrzymujemy
$$
 E_r\to \max\left(c_2,c_1-\frac{1}{8\lambda v_{1/3}}\right),\qquad
 \lambda_*=\frac{1}{8v_{1/3}(c_1-c_2)}\simeq4.708895 .
 \tag{140.3}
$$
Dla $\lambda\le\lambda_*$ graniczna wartość to $c_2$. Dla większego parametru zaczyna rosnąć. To granica na skali $n_j\log n_j$, bez twierdzenia o konkretnym pierwszym rzędzie zmiany znaku.

## 3. Częstości zależą od sposobu liczenia

Dla dowolnej ciągłej ograniczonej funkcji $F$ i rzeczywistego $N\to\infty$ mamy
$$
 \frac{1}{\log\log N}\sum_{4\le r\le N}\frac{F(E_r)}{r\log r}
 \longrightarrow \frac{1}{\log2}\int_1^2
          F(R_{1/4}(1/(3a)))\,\frac{da}{a}.
 \tag{140.4}
$$
Na pełnym przedziale $[n_j,n_{j+1})$ podstawiamy $a=\log r/L_j$. Szerokość komórki w mierze $da/a$ wynosi $\log\log(r+1)-\log\log r=1/(r\log r)+O(1/(r^2\log r))$. Na każdym $[1+\epsilon,2]$ mamy z (140.2) jednostajnie zanik poprawki $T n_j/(8r v_x)$, a więc zbieżność sum Riemanna. Pierwsza część kosztuje $O(\|F\|_\infty\log(1+\epsilon))$. Zmniejszenie $\epsilon$ do 0 daje całkę na pełnym przedziale. Każdy pełny przedział ma długość $\log 2$ w zmiennej $\log\log r$, ostatni niepełny wnosi $O(1)$ przed normalizacją. Stosujemy średnią Cesàro po pełnych przedziałach.

Zwykłe liczenie rzędów może dać różne wyniki na różnych końcach. Przy $N=n_j$ dla dowolnego stałego $0<t<1$ na $tN\le r<N$ mamy jednostajnie $x\to1/6$ dla poprzedniego indeksu specjalnego, więc $E_r\to c_2$. Przy $N=\lfloor n_j L_j^2\rfloor$ na $tN\le r\le N$ mamy jednostajnie $x\to1/3$ i koszt $O(1/(tL_j))$. Wysyłając następnie $t$ do 0 dostajemy dla $N^{-1}\sum_{4\le r\le N} F(E_r)$ odpowiednio granice $F(c_2)$ i $F(c_1)$. Dla progu ściśle między $c_2$ i $c_1$ udział rzędów powyżej progu ma więc granicę dolną 0 i górną 1. W (140.4) próg wewnętrzny nie ma atomu przez ścisłą monotoniczność. Jego częstość przy tamtej wadze wynosi $\log a_0/\log 2$, gdzie $R_{1/4}(1/(3a_0))$ jest zadanym progiem.

**Zakres.** Wnioski o $E_r$ wymagają (139.1), a dalej LXXIX i analizy z CXX–CXXXVI. [Skrypt](check_alfa_cxl.py) dotyczy prawej strony (140.2) i jej granic. Samodzielnie nie certyfikuje wyznaczników.
