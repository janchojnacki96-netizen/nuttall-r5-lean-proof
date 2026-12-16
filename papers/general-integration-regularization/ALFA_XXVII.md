# Alfa XXVII · dolna granica dla jednej wagi

16 grudnia 2026 · [G05–G07](STATUS.md) · [Górna granica](ALFA_XXVI.md) · [Dowód oszacowania interpolacji](ALFA_XXVIII.md) · [Testy](check_alfa_xxvii_xxix.py)

**Twierdzenie XXVII.1 do niezależnego audytu.** Niech $k\ge2$ będzie ustaloną liczbą całkowitą, $a,b>0$, $c\in\mathbb R$, a $P$ rzeczywistym wielomianem dodatnim na $[1,\infty)$. Dla

$$
f(t)=e^{ct^k}P(e^{bt^k})\exp(-a e^{bt^k})
$$

istnieje $K_f<\infty$ takie, że dla wszystkich dostatecznie dużych całkowitych $r$

$$
\boxed{m_f(r)\ \ge\ r-K_f\frac{r}{\log\log r}.} \tag{27.1}
$$

Tutaj $K_f$ jest stałą w oszacowaniu błędu. W szczególności dla każdego $0<\sigma<1$ od pewnego rzędu nawet $\lfloor\sigma r\rfloor$ całkowań nie wystarcza. Próg może zależeć od $f$ i $\sigma$. Nie zakładamy istnienia granicy ilorazu. Dowód dolny w XXVII–XXVIII jest niezależny od argumentu macierzowego XVIII–XXVI. Dla $f(t)=\exp(-\exp(t^2))$ podstawiamy $a=b=1,c=0,P=1,k=2$. W połączeniu z projektem dowodu XXVI.1 dostajemy dla każdej ustalonej funkcji tej klasy

$$
1\le\liminf_{r\to\infty}m_f(r)/r
\le\limsup_{r\to\infty}m_f(r)/r\le 2-\eta_f<2. \tag{27.2}
$$

W szczególności liczba całkowań rośnie co do rzędu liniowo. W terminologii G05 do wykazania istnienia jednego współczynnika nadal potrzebne jest dodatkowe rozumowanie.

**Pomysł.** Jeżeli po $m$ całkowaniach wszystkie wymagane znaki są poprawne do rozmiaru $r$, to kombinacja pierwszych $r$ kolejnych pochodnych, licząc od samej funkcji, może zmieniać znak najwyżej $r-1$ razy. Na pierwszym odcinku narzucamy znaki przez interpolację. Na drugim, rozłącznym, najwyższa pochodna oscyluje z dużo większą amplitudą. Dzięki oszacowaniu współczynników z XXVIII obie serie zmian znaku zachodzą dla tej samej kombinacji. Nie szukamy zera wielkiego wyznacznika i nie korzystamy z asymptotyki drugiej wagi.

## 1. Konieczny warunek dla słabego znaku

Piszmy $g_m=I^mf$, gdzie $Ih(t)=\int_t^\infty h(v)\,dv$. Z [G00](README.md#g00) warunek $SR_r(g_m)$ oznacza, że $\epsilon_j\det[g_m(x_i+y_l)]\ge0$ dla rosnących nieujemnych węzłów obu list oraz $j\le r$, z $\epsilon_j=(-1)^{j(j-1)/2}$.

**Lemat XXVII.2.** Załóżmy, że $g$ jest rzeczywiście analityczna na wnętrzu półosi i $g,g',\ldots,g^{(r-1)}$ są liniowo niezależne. Jeżeli pewna ich rzeczywista kombinacja ma ściśle naprzemienne znaki w $r+1$ rosnących dodatnich punktach, to $SR_r(g)$ zawodzi. Istnieją wtedy dwie listy **rozdzielonych** węzłów dające ściśle ujemny podpisany minor rozmiaru $r$.

**Dowód.** Dla dowolnych $r$ uporządkowanych punktów $x_i$ przyjmujemy $y_l=l h$, $0\le l<r$. Po kolejnych różnicach kolumn i podzieleniu przez $h^{r(r-1)/2}$ granicą przy $h\downarrow0$ jest wyznacznik z kolumnami $g^{(l)}(x_i)$. Przy $SR_r$ wszystkie takie wyznaczniki mają słaby znak $\epsilon_r$.

W macierzy o $r+1$ wierszach wartości tych funkcji w punktach naprzemiennych można zapewnić przynajmniej jeden niezerowy maksymalny minor przez dowolnie małe przesunięcie pierwszych $r$ punktów bez zmiany znaków kombinacji. Istotnie przez niezależność wyznacznik jest niezerowy dla pewnej listy, a funkcja analityczna na spójnym obszarze list ściśle rosnących nie może znikać na otwartym podzbiorze. Numerując wiersze od zera, oznaczmy przez $D_i$ wyznacznik po skreśleniu wiersza $i$. Dla wektora wartości kombinacji $v$ mamy $\sum_{i=0}^r(-1)^iD_i v_i=0$ przez rozwinięcie wyznacznika z dodatkową zależną kolumną. Wszystkie $(-1)^iv_i$ są tego samego ścisłego znaku. Minory muszą więc przyjmować oba znaki. Przy dostatecznie małym $h>0$ znak niewłaściwy zachowuje się po powrocie do rozdzielonych węzłów. To dowodzi lematu również w obecności zer innych minorów.

Niższe poziomy wykluczamy przez dziedziczenie $SR_r$ przy całkowaniu. Istotnie $Ig(x+y)=\int_0^\infty \mathbf1_{v\ge x}g(v+y)\,dv$. Rozwijając wyznaczniki i porządkując zmienne całkowania otrzymujemy na sympleksie iloczyn wyznacznika schodkowego, równego 0 lub 1, i wyznacznika dla $g$. Wszystkie całki są bezwzględnie zbieżne. Zatem porażka na poziomie $m$ daje $m_f(r)\ge m+1$.

## 2. Wspólna skala i interpolacja po lewej

Ustalmy duże całkowite $r$ oraz liczbę całkowitą $\sqrt r\le n<r$. Połóżmy

$$
m=r-n-1,\qquad d=\lfloor 7n/8\rfloor,\qquad L=\log(n/a),\qquad
T=(L/b)^{1/k},\qquad \nu=c/b .
$$

Pracujemy w zmiennej $x=t/T$. Zdefiniujmy

$$
F(x)=f(Tx)=e^{\nu L x^k}P(e^{Lx^k})\exp(-a e^{Lx^k}),\quad
D=\frac1r\frac{d}{dx},\quad Jh(x)=r\int_x^\infty h(v)\,dv .
$$

Niech $b_j=D^j F$ dla $j\ge0$, $b_{-l}=(-1)^l J^lF$ dla $l\ge1$. Wówczas $Db_j=b_{j+1}$ oraz $b_{-m}=(-r/T)^m g_m(Tx)$. W konsekwencji $b_{-m},\ldots,b_n$ są dokładnie pierwszymi $r$ funkcjami z lematu XXVII.2, z niezerowymi stałymi zależnymi od kolumny. Każda ma przedłużenie całkowite przez kolejne funkcje pierwotne.

Na ustalonym odcinku $I=[1/8,1/4]$ obowiązuje następująca nierówność dla wszystkich współczynników zespolonych.

$$
\max_{-m\le j\le n}|u_j|
\le e^{Cr}\max_{x\in I}\left|\sum_{j=-m}^n u_j b_j(x)\right|. \tag{27.3}
$$

Stała jest niezależna od $r,n$ w podanym zakresie. **Dowód zawiera [XXVIII](ALFA_XXVIII.md)**. Tam też uzyskujemy $\|b_n\|_I\le e^{Cr}$. W szczególności mamy niezależność potrzebną do lematu. Włączenie całek $b_{-m},\ldots,b_{-1}$ do (27.3) jest istotne dla współczynnika 1 w (27.1).

Weźmy $N=m+d+1$ punktów w $I$ maksymalizujących moduł wyznacznika wartości $b_{-m},\ldots,b_d$. Maksimum istnieje przez zwartość i jest dodatnie przez (27.3), zatem punkty są różne. Uporządkujmy je jako $x_1<\cdots<x_N$. Każda funkcja kardynalna tej interpolacji ma moduł najwyżej 1 na $I$, gdyż zastąpienie jednego wiersza wartościami w dowolnym punkcie $I$ nie zwiększa modułu wyznacznika. Interpolując wartości $(-1)^i-b_n(x_i)$ dostajemy rzeczywistą funkcję

$$
H=b_n+B,\qquad B=\sum_{j=-m}^d u_j b_j,\qquad
H(x_i)=(-1)^i,\qquad \max_j |u_j|\le e^{C_1r}. \tag{27.4}
$$

Ostatnia osłona wynika z $\|B\|_I\le N(1+\|b_n\|_I)$ i (27.3) z zerowymi pozostałymi współczynnikami. Dotąd mamy $m+d$ zmian znaku.

## 3. Oscylacje jednej pochodnej po prawej

Użyjemy rzeczywistych punktów $x=1+y/(kL)$ z $y$ w stałym przedziale. Oznaczmy

$$
h_L(z)=L((1+z/(kL))^k-1),\qquad
\lambda=\nu+\deg P,\qquad c_P>0
$$

gdzie $c_P$ jest wiodącym współczynnikiem $P$. Mamy dokładnie

$$
F(1+z/(kL))=c_P e^{\lambda L} A_L(z)\exp(-n\exp(h_L(z))),\qquad
A_L(z)=e^{\nu h_L(z)}\frac{P(e^{L+h_L(z)})}{c_P e^{(\deg P)L}} .
$$

Na zwartych zbiorach $h_L(z)=z+O(1/L)$, $A_L(z)\to e^{\lambda z}$ wraz z ustalonymi pochodnymi. Pokażemy, że dla każdego dużego $n$ na stałym przedziale $y$ istnieje ciąg punktów z co najmniej $n/5$ zmianami znaku $b_n$, a w każdym z nich

$$
|b_n(1+y/(kL))|\ \ge\ e^{-C_2 n}\left(\frac{k L n}{r}\right)^n. \tag{27.5}
$$

**Okrąg graniczny.** Weźmy $u\in[\pi/4,\pi/2]$ i

$$
R=u/\sin u,\quad z_*=R e^{i(\pi-u)}=-u\cot u+iu,\qquad
y=u\cot u-\log R .
$$

Funkcja $y$ ściśle maleje, gdyż $u\cot u$ maleje i $R$ rośnie. Jej obraz oznaczmy przez $J_0$. Mamy $z_*\exp(y+z_*)=-1$. W całce Cauchy'ego dla pochodnej rzędu $n$ faza na okręgu promienia $R$ w granicy $L\to\infty$ jest równa

$$
\phi(\theta)=-\exp(y+R e^{i\theta})-i\theta .
$$

Pochodna jej części rzeczywistej to $R\exp(y+R\cos\theta)\sin(\theta+R\sin\theta)$. Na $(0,\pi)$ funkcja $\theta+R\sin\theta$ rośnie, potem maleje do $\pi$, przekracza $\pi$ i pozostaje poniżej $2\pi$. Jedyny wewnętrzny punkt maksimum części rzeczywistej to $\theta_*=\pi-u$. Mamy $\phi'(\theta_*)=0$, $\phi''(\theta_*)=-(1+z_*)$ z częścią rzeczywistą ściśle ujemną, jednostajnie po $u$. Drugie maksimum jest sprzężone. Poza ustalonymi małymi otoczeniami występuje wspólny dodatni spadek przez zwartość.

**Okrąg dokładny.** Rozwiązujemy w pobliżu $z_*$ równanie

$$
z_L h_L'(y+z_L)\exp(h_L(y+z_L))=-1.
$$

Pochodna lewej strony w granicy to $(1+z_*)\exp(y+z_*)\ne0$. Twierdzenie o funkcji uwikłanej i zwartość dają jedną bliską gałąź $z_L=z_*+O(1/L)$ na całym przedziale $J_0$. Piszemy $R_L=|z_L|$, $\theta_L=\arg z_L\in(0,\pi)$ i

$$
\phi_L(\theta)=-\exp(h_L(y+R_L e^{i\theta}))-i\theta .
$$

Granice i lokalne pochodne są jednostajne. Zatem oba dokładne punkty $\pm\theta_L$ są jedynymi maksimami części rzeczywistej, z jednostajną wklęsłością w ich otoczeniu. Korzystamy z dokładnej fazy. Zastąpienie jej granicą pod wykładnikiem spowodowałoby niekontrolowany błąd rzędu $n/L$ w argumencie.

Ze wzoru Cauchy'ego dla pochodnej i całki Gaussa otrzymujemy

$$
\begin{aligned}
b_n(1+y/(kL))={}&
\frac{c_P e^{\lambda L}n!}{\sqrt{2\pi n}}
\left(\frac{kL}{r R_L}\right)^n
\exp(n\Re\phi_L(\theta_L))\\
&\cdot\left[2\Re\left(B_L(y)\exp(in\Im\phi_L(\theta_L))\right)+O(n^{-1/5})\right],\\
B_L(y)={}&\frac{A_L(y+z_L)}{\sqrt{-\phi_L''(\theta_L)}}.
\end{aligned} \tag{27.6}
$$

Pierwiastek ma dodatnią część rzeczywistą. Istotnie w oknie $|\theta-\theta_L|\le n^{-2/5}$ błąd wykładnika po wyjęciu wyrazu kwadratowego wynosi $O(n^{-1/5})$, a błąd amplitudy $O(n^{-2/5})$. Poza oboma oknami koszt po wyłączeniu maksimum jest $O(\exp(-c'n^{1/5}))$. Dolne okno daje sprzężenie górnego. Współczynnik $B_L$ jest oddzielony od zera i ma ciągły argument ograniczony jednostajnie, bo zbiega jednostajnie do ciągłej funkcji bez zer na przedziale.

W granicy część urojona w górnym siodle wynosi

$$
\Im(1/z_*)-\theta_*=-\pi+u-\frac{\sin^2u}{u}.
$$

Wartości w obu końcach parametryzacji różnią się dokładnie o $\pi/4$, gdyż $\sin^2 u/u=2/\pi$ na obu końcach. Ciągły argument $n\Im\phi_L(\theta_L)+\arg B_L$ pokonuje więc pomiędzy końcami odległość $n(\pi/4+o(1))$. Kolejne wielokrotności $\pi$ pomiędzy wartościami końcowymi można trafić w kolejności przez ciągłość, nawet bez monotoniczności argumentu. W tych punktach nawias w (27.6) ma naprzemienne znaki i moduł oddzielony od zera. Po ewentualnym odwróceniu listy dostajemy co najmniej $n/5$ zmian w rosnących punktach. Ograniczoność $R_L$, fazy i nierówność $n!\ge(n/e)^n$ dają (27.5).

## 4. Zachowanie obu zbiorów znaków

Dla $y\in J_0$ na dysku promienia 1 w zmiennej $y$ mamy z §3 osłonę $|F|\le e^{C n}$. Z Cauchy'ego dla $0\le j\le d$ wynika

$$
|b_j(1+y/(kL))|\le e^{C n} j!(kL/r)^j
\le e^{C n}\max(1,kLn/r)^d .
$$

Dla $j=-l<0$ na rzeczywistym odcinku wystarcza $|b_{-l}|\le e^{C r}$, jak w XXVIII §1. Z (27.4) dla $Q=kLn/r>1$ dostajemy w punktach (27.5)

$$
|B/b_n|\le \exp(C_3r) Q^{-(n-d)}. \tag{27.7}
$$

Stała $C_3$ obowiązuje wspólnie dla $\sqrt r\le n<r$. Ustalamy teraz $A>16(C_3+1)$ i wybieramy

$$
n=\left\lceil\frac{A r}{\log\log r}\right\rceil,\qquad m=r-n-1.
$$

Od pewnego miejsca $\sqrt r\le n<r$, $Q>1$, $\log Q\ge(\log\log r)/2$ i $n-d\ge n/8$. Prawa strona (27.7) jest najwyżej $e^{-r}$. Wszystkie wybrane znaki po prawej pozostają więc zachowane. Dla dużego $r$ punkty te leżą na prawo od $I$. Łącząc dwie listy możemy nie doliczać żadnej zmiany między nimi. Sama suma wewnętrznych zmian wynosi co najmniej

$$
m+d+n/5\ \ge\ m+7n/8-1+n/5\ \ge\ m+n+1=r .
$$

Lemat XXVII.2 daje porażkę $SR_r$ dla $g_m$, zatem $m_f(r)\ge m+1=r-n$. To dowodzi (27.1).

**Zakres i ograniczenia.** Stałe i próg są egzystencjalne. Sposób wyboru $n$ nie przewiduje wartości dla małych $r$. Teza dotyczy rozdzielonych minorów z G00. Argument nie wymaga, aby ujemny wrońskian miał rozmiar dokładnie $r$ ani by występował w zerze. Nie wynika z niego, że wszystkie poziomy powyżej $r$ są dopuszczalne. Kluczową przesłankę (27.3), w szczególności jej zależność od $r$ zamiast od $n$, weryfikujemy oddzielnie.

## 5. Niezależny skończony świadek w rzędzie 100

Dla $f(t)=\exp(-\exp(t^2))$ mamy

$$
\boxed{m_f(100)\ge35.} \tag{27.8}
$$

To odrębna dolna granica. Nie podstawiamy $r=100$ do (27.1). W [programie weryfikującym](verify_alfa_xxvii_r100.py) zapisano 66 liczb całkowitych $C_j$ i 101 punktów $t_i$ o mianowniku 100. W tych punktach, numerowanych od zera, sprawdzamy

$$
(-1)^i\sum_{j=0}^{65} C_j\,\frac{f^{(j)}(t_i)}{j!\, f(t_i)}
\ \ge\ 10^{21}-1 .
$$

Po wymnożeniu przez $f(t_i)>0$ zostaje jedna stała kombinacja pochodnych. Ponieważ $g_{34}^{(34+j)}=f^{(j)}$ dla $0\le j\le65$, mieści się w pierwszych 100 funkcjach lematu XXVII.2. Ich niezależność również dla tego skończonego rzędu wynika z zaniku. Gdyby kombinacja znikała tożsamościowo, po 34 różniczkowaniach mielibyśmy niezerowe równanie liniowe o stałych współczynnikach dla $f$. Dla każdego ustalonego $j$ mamy jednak $f^{(j)}/f\sim(-2t e^{t^2})^j$ przy $t\to\infty$ (dla $j=0$ równość). Istotnie w rekurencji $U_{j+1}=U_j'-2t e^{t^2}U_j$, $U_0=1$, każdy $U_j$ jest wielomianem w $e^{t^2}$ o współczynnikach wielomianowych w $t$, ze współczynnikiem $(-2t)^j$ przy najwyższej potędze. Dominacja najwyższego rzędu wyklucza zależność. Lemat daje ujemny podpisany minor na poziomie 34 i w konsekwencji (27.8).

**Jak odtworzyć sprawdzenie.** Uruchomić w tym katalogu polecenie

~~~bash
python3 verify_alfa_xxvii_r100.py
~~~

Weryfikacja korzysta wyłącznie z arytmetyki całkowitej. Dla $a_j=[z^j]\exp((t+z)^2)$, $v_j=[z^j]f(t+z)/f(t)$ stosujemy

$$
a_0=e^{t^2},\quad a_{-1}=0,\quad ja_j=2t a_{j-1}+2a_{j-2},
\qquad v_0=1,\quad jv_j=-\sum_{l=1}^j l a_l v_{j-l}.
$$

Obie rekurencje wynikają z różniczkowania. Przy $0<t^2<6$ po wyrazie 250 w szeregu dla $a_0$ ilorazy są mniejsze niż $1/2$, więc pominięty ogon jest mniejszy od ostatniego użytego wyrazu. Przedziały mają końce całkowite w jednostkach $10^{-160}$. Przy dzieleniu dolny koniec zaokrąglamy w dół, górny w górę, a przy mnożeniu sprawdzamy wszystkie cztery pary. Poszukiwanie współczynników przez interpolację zmiennoprzecinkową nie jest przesłanką weryfikacji. Nie wyznaczyliśmy minimum rzędu 100 ani dodatniości po 35 całkowaniach.

## 6. Dalszy zakres

[XXIX](ALFA_XXIX.md) podaje oddzielny dowód oszacowania interpolacji przy rozgałęzieniu w zerze i przenosi **dolną** granicę na skończone sumy przy każdym ustalonym $k>0$, $k\ne1$. Nie rozszerza górnej granicy z XXVI. W szczególności nie zmienia zakresu (27.2).
