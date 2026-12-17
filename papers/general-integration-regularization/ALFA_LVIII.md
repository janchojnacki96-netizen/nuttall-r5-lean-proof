# Alfa LVIII · zmiana fazy przy całkowitym rozmiarze i poprawka dla kwadratu

17 grudnia 2026 · [Punkt 1](STATUS.md) · [Ruchomy koniec](ALFA_LVI.md) · [Dwa siodła](ALFA_LVII.md) · [Kontrole](check_alfa_lvi_lviii.py) · [Dokładniejszy próg](ALFA_LIX.md)

**Twierdzenie LVIII.1 · projekt dowodu wymagający niezależnego audytu.** Dla $f(t)=\exp(-\exp(t^2))$ z argumentów XXXIX–XL, XLV oraz LVI–LVII otrzymujemy
$$
\boxed{\displaystyle
m_f(r)=r-\frac{r}{2\log r}
+(2\log2+o(1))\frac{r}{\log r\,\log\log r}.}
\tag{58.1}
$$
Krytyczne są tu również XX.2 i XXIII w wersji ze zbliżającymi się końcami z XL §3. Dwa wyrazy poprawki pochodzą z jednego argumentu z dopasowaniem znaku. Nie przenosimy go na wszystkie całkowite $k$ ani na ogólne wielomiany. [Skończone wyniki](ALFA_LV.md) nie używają tego twierdzenia.

## 1. Poziom całkowania i zmiana rozmiaru

Ustalamy $H<H_c=8\log2$ dostatecznie blisko $H_c$ jak w LVII. Dla dowolnego dużego całkowitego $r$ bierzemy
$$
m=\left\lfloor r-\frac r{2\log r}
           +\frac{H r}{4\log r\,\log\log r}\right\rfloor,\quad
 q=m/2,\qquad r-(\log r)^2\le p\le r.
\tag{58.2}
$$
Na razie pozwalamy $p$ zmieniać się w sposób ciągły w funkcjach skalarnych. W całym zakresie $\theta=O(1/\log r)$ mamy $L=\log r+O(\log\log r)$, $\varepsilon\sim1/(2\log r)$, $\lambda=p/q$ i
$$
 hB/\varepsilon\to H,\qquad B=\log(1/\varepsilon).
$$
Błędy od $p-r$ i zaokrąglenia w $m$ są tutaj $O((\log r)^2/q)$ przed pomnożeniem przez $B/\varepsilon$.

Dla wartości przy $p=r$, $\theta=0$ ustalamy dodatnią liczbę
$$
A_r=\left|\mathcal A_* K_*(w_*,w_*)\right|_{p=r,\ \theta=0},
$$
w notacji (57.3), (20.3). Jest ona $q^{o(1)}$ w obie strony. Rzeczywiście $ig'(w_*)=-b/(2((w_*-a)^2+b^2))$ ma moduł porównywalny z $b$ i $\mathcal D^{\pm1}=q^{o(1)}$ z XL §3. To samo zachodzi w całym zakresie. Potrzebne będzie także
$$
 \mathcal A_* K_*(w_*,w_*)=-A_r(1+o(1))
\tag{58.3}
$$
jednostajnie w tym zakresie.

Dla jasności oszacujmy zmianę czynnika Szegő w otoczeniu 2. Logarytm $\mathcal D$ to średnia po obwodzie z XXXIX §1 z czynnikiem $T(w)/2$ i funkcją $\log f_0(\xi)/(\xi-w)$ jak w XX §3. Obwód dobieramy tak, by dysk przy 2 pozostał na zewnątrz. Można to zrobić przez wcięcie przy dodatniej osi, ponieważ łuk przecina ją w granicy w $2\rho_0<1$. Na radialnych częściach przy ujemnej osi zachowujemy odległość rzędu $b$ od końców. Na całym obwodzie, dla małych zespolonych zmian z LVII §4, $\log f_0$ jest ograniczony z gałęzią od dodatniej osi. Stąd $\log\mathcal D=O(1+|\log b|)=O(B)$ i to samo dla pochodnej po $w$ w mniejszym dysku. Pochodne po $\lambda,\theta$ przy ustalonym $w$ są odpowiednio $O(B/h)$, $O(B^2)$ przez Cauchy'ego z LVII §4. Po pomnożeniu przez $O((\log r)^2/q)$ i $O(\varepsilon)$ oba błędy znikają. Przejście od 2 do $w_*$ kosztuje $O(\varepsilon B)$. Wartość $\mathcal D(2)$ jest rzeczywista dodatnia przez symetrię wzoru na logarytm. Wreszcie $b$ zmienia się o czynnik $1+o(1)$ przez (39.2) i (56.1), a $\mathcal A_*\to1/\sqrt{2\pi}$. To daje (58.3). Do tego rachunku używamy wyłącznie amplitudy modelowej $f_0$.

## 2. Wybór fazy bez założenia o równomiernym rozkładzie

Dla każdego rzeczywistego $p$ w (58.2) wybieramy $\theta(p)$ z
$$
q\,\Re F_*(p/q,\theta(p))=\tfrac12\log q-\log A_r .
\tag{58.4}
$$
Przez (57.2) przy $\theta=0$ lewa strona jest znacznie większa, a przy $\theta=(H_c-H)/(2\log r)$ mniejsza od prawej. Z (57.4) mamy jednoznaczność w tym przedziale i
$$
\theta(p)\sim(H_c-H)\varepsilon/4,\qquad
\theta'(p)=(1+o(1))B/(4q).
$$
Różniczkujemy $\Psi(p)=q\Im F_*(p/q,\theta(p))$. Ponieważ $q$ jest tu stałe, (57.4) daje
$$
\Psi'(p)=\Im\partial_\lambda F_*+q\theta'(p)\Im\partial_\theta F_*
        =(\pi/2+o(1))\varepsilon B .
\tag{58.5}
$$
Czynnik $(-1)^p$ z (57.3) jest wyłączony. Zmiana $\Psi$ na przedziale (58.2) dąży do nieskończoności, a między kolejnymi **parzystymi** rozmiarami jest $o(1)$. Istnieje więc parzysty całkowity $p$ w tym przedziale z $\Psi(p)=0\bmod 2\pi$ z dokładnością $o(1)$. Dopiero dla tego $p$ bierzemy wyznacznik.

## 3. Ujemny świadek

Dla wybranego $p$ porównujemy $\theta_1=\theta(p)$ i $\theta_2=\theta_1+1/q$. Niech
$$
 Z=(-1)^p q^{-1/2}\mathcal A_* K_*(w_*,w_*) e^{q F_*}.
$$
Przez (58.3)–(58.5) w pierwszym punkcie $Z=-1+o(1)$. W drugim $Z=-e^{-4}+o(1)$ przez (57.4). W obu $q\Re F_*=O(\log q)$, wariacja okien w LVII jest $q^{o(1)}$, a wariacja dopełnienia jest $O_N(q^{-N})$ dla każdego $N$. Możemy zastosować ten sam lemat jak w LIV §3. Współrzędne $w$ obu okien leżą w stałym dysku przy 2 i mają tam osłony $q^{o(1)}$ dla jądra i pochodnych. Błąd zastąpienia jądra przez model jest $O(q^{-1/5+o(1)})$ przez LVI §3. Błąd redukcji okien jest $O(q^{-1/2+o(1)})$ przez ich szerokość. Wobec $Z=O(1)$ i (58.3) względne $o(1)$ w (57.3) wystarcza do osiągnięcia bezwzględnego $o(1)$ w wyznaczniku. Z (54.5) z obecnymi $a,b,w_*$ mamy
$$
 \frac{\det M}{\det M^\circ}=|1+Z|^2-\beta^2|Z|^2+o(1),
 \qquad
 \beta^2=\frac{4d_+d_-}{(d_++d_-)^2}\to1
$$
przez $d_\pm=|w_*-(a\pm ib)|\to4$. Zatem granice wynoszą $-1$ oraz $1-2e^{-4}>0$.

Przy ustalonych całkowitych $p,m$ macierz odniesienia jest rzeczywista i odwracalna dla całego odcinka między tymi czasami. Zależy ciągle od $\theta$ przez wybór gałęzi końców w LVII §4, wykres radialny i konstrukcję LVI §3. Można używać tych samych promieni rur z jednostajnym zapasem oraz tych samych odcięć po przeskalowaniu. Stąd jeden z dwóch podpisanych wrońskianów jest ujemny. Oba czasy są dodatnie. Przez XXI §1 i XXVII §1 mamy $m_f(r)>m$ dla każdego dostatecznie dużego $r$.

## 4. Domknięcie na poziomie projektu

W (58.2) można przechodzić z $H$ do $H_c$ od dołu po wzięciu granicy dolnej w $r$. Z LVI §5 wynika granica górna po przejściu od góry. Obie dotyczą ilorazu
$$
\left(m_f(r)-r+\frac r{2\log r}\right)\frac{\log r\,\log\log r}{r}.
$$
Zgodny współczynnik to $H_c/4=2\log 2$, jak w (58.1). W szczególności proponowany pierwszy wyraz oszczędności to $r/(2\log r)$. Wniosek nie mówi, od którego rzędu błąd jest mniejszy od dowolnie zadanej części drugiej poprawki.

**Najważniejsze do kontroli.** Potrzebna jest niezależna weryfikacja całej konstrukcji od (56.2) do (57.4), w tym kontynuacji parametrów na skali $h$, zależności $K_*$ od małego $b$ oraz wspólnej geometrii pierwszej kolumny. Utrata dolnego oszacowania w tym argumencie pozostawiłaby wcześniejsze (40.2) i certyfikaty LV. Testy skalarne nie sprawdzają osłon operatorowych ani znaków dla nieskończonej rodziny rozmiarów.
