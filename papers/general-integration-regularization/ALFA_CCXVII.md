# Alfa CCXVII · kontrola macierzy od łuku do nieskończoności

17 grudnia 2026 · [A1](PLAN_ABC_PO_CXCVIII.md) · [XX §3](ALFA_XX.md) · [XXIII](ALFA_XXIII.md) · [LIII](ALFA_LIII.md) · [CI](ALFA_CI.md)

**Zakres.** Poniżej sprawdzamy implikację od danych skalarnych XX §3 i XXIII §1 do jądra dla A i B, lokalną deformację LIII oraz dopasowanie zakresów. To kontrola wewnętrzna. Wejściami pozostają konstrukcja łuku i znaki faz skalarnych XIX, XXIV, (36.2)–(36.8), XLI, XLIV, LII dla odpowiednich wag. Nie przyjmujemy odwracalności macierzy, normy Cauchy'ego ani wzoru (101.2). W §3 wzmacniamy ten wzór. W szczególności nie przedłużamy mechanicznie rzeczywistej (36.9) na całą płaszczyznę.

## 1. Którą macierz można odwracać

Piszemy $H=\log q$, $s=1-p/q$, $C=kLs$, $S=(1-\theta)C$, $A=a+i b_K$ z $b_K\to2$. Wiersze poniżej dotyczą $m=2q$ całkowitego, $p\ge1$ całkowitego w (36.1), $\theta\le\theta_c<1$, przy ustalonym $k$. Zakładamy $c_-/(H\log H)\le s\le c_+/H$ ze stałymi dodatnimi. Przy $p=r+O(1)$ i poziomach CCXI–CCXIII, gdy $q-r\asymp r/(T V)$, $V=W$ lub $U\to\infty$, $U=O(W)$, oba ograniczenia wynikają bezpośrednio, również po zaokrągleniu. Przy dodatnim progu A mamy $s\asymp1/H$. Poziom pomocniczy z rzeczywistym $p$ lub niecałkowitym $2q$ służy wyłącznie do działań i modelu. Poza pasem potrzebna jest osobna redukcja XXXIV, XXXVIII. Nie obejmujemy jej przez XX.2.

| Użycie | Waga na skończonym $\Sigma$ | Kontrola drogi i argumentów |
|---|---|---|
| LIII, LXXIX, CCXVI z $S>0$ i $1+S>P(1-k)(1-\theta)$ z zapasem | Pełna (36.6), interpolowana identycznie w reszcie, z (36.8) w wersji XLIV §2 | Pion i łuk przesunięte z XXXVII, wyjście LIII na zwartej karcie $U\in(0,1)$, zob. §4 |
| XC, XCIII, CLXXXVII przy dodatnim brzegu | Tylko pierwsza waga z (41.2) przy $B_1=0$ | (90.2), do wysokości końca przesunięcie $\ge\varepsilon^6$. Przy przecięciu wyjścia odstęp od $K$ rzędu co najmniej $y^2\gtrsim H^{-2}$ |
| CLVI, CLVII, CXCII, CCXII–CCXIII | Pierwsza waga jak wyżej, także gdy $C\to0$, pozostałe wpisy dodawane liniowo | Na pionach $v/b$ części rzeczywiste są $\gtrsim b^{-1}$ przy ograniczonej skali. Dla $w=v/c$ na pionie z łukiem CLXXII mamy **moduł** $\ge d_*/c$ z ustalonym $d_*>0$. Na skoku używa się promienia (37.1) poza $K$ z osobnym oszacowaniem początku |
| Rozmieszczone razem argumenty | Dla każdej pary zawsze to samo $M^\circ$ i ta sama interpolacja | Dyski wewnętrzne w stałej odległości od $K$, końcowe w odległości $\gg H^{-8}$, dowolne argumenty poza dużym kołem |

W szczególności LIII.1 ze współczynnikiem $(qj)^{-1/2}$ jest o **theta**. Dla innych wag używamy jej geometrii i jakobianu. Zmienia się amplituda jak w (79.3), (131.2). Przy $C\to0$ nie stosujemy założenia $S\gtrsim1$ do pełnej sumy. W rachunku dla wyjść wystarcza (101.1) z $\chi\gtrsim1/H$, bo $a=2(\varepsilon+s)+O(\varepsilon^2)$ i w (101.1) ujemny wyraz ma czynnik $\varepsilon$ niezależny od $s/\varepsilon$. Bierzemy rurę $h\gtrsim1/H$, $\eta_q=O(q^{-1/5} H^{C_0})$, gdzie stała $C_0$ obejmuje stratę przy całkowaniu modułu. Nie zakładamy małości $f_q-f_0$ na całej nieskończonej drodze.

## 2. Kontrola odwracalności

| Etap | Sprawdzenie i koszt |
|---|---|
| Otwarcie | Dla $\mathcal C$ z mianownikiem $s-w$ różnica śladów to gęstość. Przy $a_\pm=f_q^{-1}e^{-q\varphi_\pm}$ zachodzi $L(a_-)J_f L(a_+)=\left(\begin{smallmatrix}fa_+&f\\fa_-a_+-1/f&fa_-\end{smallmatrix}\right)$. Dolny lewy wpis znika, bo $q(\varphi_++\varphi_-)\in2\pi i\mathbb Z$. |
| Na obu końcach | Wstawienie $Y_2=-Y_0-Y_1$ do czterech par kolumn XX daje kolejno $A_4^{-1}A_1=U$, $A_2^{-1}A_1=L$, $A_3^{-1}A_2=J_1$, $A_4^{-1}A_3=L$. Bezpośrednio $\operatorname{diag}(-i,i) B_A=B_AJ_1$. Na dole po odbiciu i odwróceniu kierunku plus pozostaje plusem. Zamiana $\ell$ na $\bar\ell$ mnoży oba skrajne czynniki przez $(-1)^p$, gdyż $q(\ell-\bar\ell)=2\pi ip$. |
| Dopasowanie | Przeciwobrazy okręgów o promieniu $\rho=H^{-10}$. Po obrocie argumenty Airy'ego mają kąty w module $\le2\pi/3$. Błąd $O(q^{-1}\rho^{-3/2})$ po sprzężeniu przez $N$ kosztuje dodatkowo $O(\rho^{-1/2})$. Klin z kątem odległym od granicy o $\gtrsim\chi$ daje część $O(\rho^{-1/2}e^{-c q\chi\rho^{3/2}})$. Łącznie $E=O(H^{20}/q)$ w $L^\infty,L^2,L^1$. |
| Amplituda | W logarytmie $D_q/\mathcal D$ odejmujemy wartość logarytmu $f_q/f_0$ w punkcie przy odległości $<h/2$. Iloraz różnicowy kosztuje $O(\eta_q/h)$ z Cauchy'ego blisko i z dwóch osłon dalej. Całka z $\lvert ds/T(s)\rvert$ jest ograniczona przez całkowalność odwrotnego pierwiastka. Poza rurą wystarcza odległość, a przy nieskończoności ograniczony stosunek $T(w)/(s-w)$. |

Wzory specjalne są podane w [DLMF 9.2.12](https://dlmf.nist.gov/9.2.E12) i [9.7.5–6](https://dlmf.nist.gov/9.7#ii). Wykładnik dopasowania spełnia $q\chi\rho^{3/2}\gtrsim q/H^{16}$.

Dla kontroli normy projekcji można ominąć dokładną stałą w (23.1). Na jednym brzegu odejmujemy jądro prostej. Iloraz cięciwy i długości oraz ograniczona druga pochodna dają ograniczoną resztę. Na dwóch przeciwległych brzegach wystarcza nawet test Schura na $C/(|t-s|+\rho)$, który daje $O(1+|\log\rho|)$. Aby odzyskać (23.1), odejmujemy $1/(t-s+i\sigma\rho)$. Rozwinięcie mianownika wokół $s$ daje resztę $O(1)$ po odjęciu przesunięcia rzeczywistej wielkości $\Delta(s)$ z (23.2), a wymiana $\Delta(s)$ na $\sigma\rho$ kosztuje $C\rho/(|t-s|+\rho)^2$ z całką $\le2C$ w obu kierunkach. Odjęty splot ma normę $\le2\pi$ przez wykładniczy mnożnik na półosi. Dla jednej krzywej zamkniętej przeskalowanie przez $\rho$ zachowuje normę. Węzły po tym przeskalowaniu mają kąty oddzielone od 0, więc działa $1/(s+t)$ z wagą $t^{-1/2}$ i stałą $\pi$. Odległa część pary z okręgiem daje kwadrat normy Hilberta–Schmidta $\le C\rho\int_{3\rho}^\infty t^{-2}dt$. Liczba części jest stała dla konstrukcji XXIII §3. W środkowej części korzystamy z analitycznych przedłużeń z CI §1, więc przy odsunięciu normalnym mamy też potrzebną kontrolę krzywizny. Sama informacja o długości nie wystarcza.

Dla wektora wielomianowego stopnia $<p$ z zerowymi momentami druga kolumna po normalizacji zanika co najmniej jak $w^{-1}$, bo pierwsze $p$ współczynników Cauchy'ego znikają. W węzłach wewnętrznych logarytmy od części stałej gęstości kasują się na dwóch kolejnych łukach. Na obcięciu pozostaje najwyżej logarytm. Małe okręgi dają $O_q(t|\log t|)$, więc po usunięciu skoków modelowych równanie dla śladu ma postać $R_-=\mathcal C_-(R_-\mathcal E)$. Norma jest $\le C E<1$ dla dużych $q$. Zatem ślad, wiersz i sam wielomian znikają. W wersji monicznej ta sama kontrakcja z członem wolnym $I$ daje $\|R_--I\|_2=O(E)$ i $\|R_-\mathcal E\|_1=O(E)$. Nie użyto odwracalności rozmiaru $p-1$.

## 3. Pierwsza kolumna i poprawa przy dużym argumencie

Dla $d=H^{-8}$ i $n=Ne_1$ na wyjściu $\mathcal E(s)n(s)=0$. W odległości $<d/2$ od punktu $w$ odległego od $K$ o co najmniej $d$ jedynym możliwym konturem błędu jest wyjście. W całce na różnicę pierwszych kolumn zastępujemy tam $n(w)$ przez $n(w)-n(s)$, co po podzieleniu kosztuje $O(d^{-5/4})$ z Cauchy'ego. Dalej koszt jest taki sam z $|n(w)|=O(d^{-1/4})$. Po zamianie amplitudy osłona kolumny wynosi $O(d^{-1/4}(\eta_q/h+E/d))$. W wyznaczniku dwóch kolumn dodatkowy koszt to $d^{-1/4}/d$, także na przekątnej przez odjęcie wartości w pierwszym punkcie i użycie Cauchy'ego na $d/2$. Dostajemy (23.3) z błędem
$$
 O(q^{-1/5}H^{13+C_0}+q^{-1}H^{40})
$$
i dodatkowym $O_j(H^{8j})$ dla pochodnych rzędu $j$. Kolumna wielomianowa jest regularna na wyjściu i w punkcie obcięcia. Znak ilorazu wynika z normalizacji $S_0$ przez moment $-1$, bo w $\mathcal C$ wyraz wiodący to $-1/w$.

**Wzmocnienie.** Przy $|w|,|z|\ge B$ ze stałym dostatecznie dużym $B$ mamy
$$
 |K_q-K_*|\le\frac{O_{\log}(q^{-1/5})}{|wz|},\qquad
 K_q(w,w)=-\frac{b_K}{2((w-a)^2+b_K^2)\mathcal D(w)^2}
       +\frac{O_{\log}(q^{-1/5})}{|w|^2}.\tag{217.1}
$$
Istotnie w zmiennych $\xi=1/w,\zeta=1/z$ oba jądra znikają na obu osiach. Dla $K_q$ jest to dokładne z $q\lambda=p$ i stopnia $\le p-1$ w każdym argumencie. Dla modelu z (20.3) po wyłączeniu $\xi\zeta$ zostaje iloraz różnicowy funkcji analitycznych w dysku, również przy $(0,0)$. Stosujemy dwukrotnie zasadę maksimum do różnicy po podzieleniu przez $\xi\zeta$, na torusie $|w|=|z|=B$. Na mniejszym dwudysku działa też Cauchy dla każdej ustalonej pochodnej. Gdy tylko jeden argument jest daleki, ten sam rachunek daje jeden czynnik odwrotny.

Przez $\mathcal D(\infty)=1+o(1)$ z XXXVI §5 i $b_K\to2$ dostajemy $w^2K_q(w,w)\to-1$ w każdym kierunku. W szczególności dla $w=v/b$ lub $v/c$ przy $|v|\asymp1$ model ma moduł odpowiednio $\asymp b^2$ lub $\asymp c^2$, na dodatniej osi znak ujemny. W (101.3) dokładnie $1-\beta^2=(d_+-d_-)^2/(d_++d_-)^2\le4 b_K^2/(d_++d_-)^2$. Dwa punkty w obu dalekich oknach dają więc współczynnik kwadratowy $O(|w|^{-2})$ przy ograniczonej znormalizowanej masie. Przy sumach najpierw łączymy masy jak w CLXX §3.

## 4. Lokalny kontur i rozmiar reszty

Przy $U$ w zwartym podprzedziale $(0,1)$ i $y=\Im z$ w stałym dodatnim przedziale $\Im x\gtrsim\varepsilon$. Na górze w momencie przed normalizacją poziomy łącznik na wysokości $V$ przy ustalonym $q$ kosztuje najwyżej $C_q(1+V)^{2p-2-m}e^{-qV\Im x}$. Łuk omija 0 powyżej końca $K$. Po normalizacji $A_0''=-ic(U)$, $c(U)>0$ przy $2il_U$, więc $\Re((-1+i)^2 A_0'')=-2c(U)$. U dołu odcinka siodłowego pochodna pozioma ma znak ujemny, u góry dodatni. Zatem na obu łącznikach największa wysokość jest przy pionie. Na wysokościach $l'$ poniżej i powyżej siodła odpowiednio $U-X_{l'}<0$ i $>0$, więc wybór $+H_1$ oraz $-H_1$ w (44.5) daje ubytek co najmniej $c_h H_1\varepsilon$ poza środkowym pasem. Wybieramy długość odcinka przed $H_1$, a na nieskończonej części korzystamy z $\Re x\gtrsim1$ i (36.4), jak w LIII §3. Dolne drogi są sprzężone po odwróceniu kierunku.

W drugiej zmiennej $F''/\varepsilon\to-2il Z^d$, więc $\Re((1-i\kappa)^2 F''/\varepsilon)\to-4\kappa l Z^d<0$. Przy $t_0>0$ małym i $\delta_0=\kappa t_0$ mamy $e^{-t_0}\sin\delta_0<\delta_0<e^{t_0}\sin\delta_0$. To sprawdza oba znaki z (53.2) poza odcinkiem. Na łącznikach $U_\pm$ dodatni wkład za linią $P$ jest $O(\delta_0)$ przy ograniczonym z góry $t$. Gdy $t$ rośnie do $+\infty$, droga pozostaje poniżej $P$. Przy przejściu do $P+H$ stosuje się odrębne osłony LXXIX lub CCXVI. Na dwóch odcinkach wyraz mieszany znika przez $A'(w(x))+x=0$. Dla promieni $(q\varepsilon)^{-1/2}H^2,q^{-1/2}H^2$ reszta jest $O(q^{-1/2}\varepsilon^{-1/2}H^6)$, poza nimi wewnątrz karty strata $\gtrsim H^4$. Jakobian $(-1+i)(1-i\kappa)x'(u_*)/(2\pi i)$ razy $2\pi/(q\sqrt{\varepsilon D_wD_u})$ oraz $\sqrt{q/(2\pi\varepsilon)}$ daje (53.3) po wyjęciu $q^{-1/2}$ i czynnika theta. To uzasadnia lokalną część (53.1) przy danych LII.

Przy $j$ punktach okien o promieniu $\omega_q$ i $l$ punktach reszty koszt po odjęciu wierszy to co najwyżej $(2e)^{j+l}A_q^j B_q^l\omega_q^{(j-2)_+}$, gdy $A_q$ obejmuje wariacje okien i suprema jądra i pochodnych, $B_q$ odpowiednio resztę. Dla $A_q=q^{o(1)}$, $B_q=q^{-D}$ przy dowolnie dużym $D$, $\omega_q\le q^{-c}$, suma z $j\ge3$ jest $q^{-c+o(1)}$, a z $l>0$ jest $q^{-D+o(1)}$. W stopniach 1–2 błędy są $O((\omega_q+q^{-1/5})q^{o(1)})$. Dla funkcjonałów o wielkiej wariacji używamy zamiast tego normy testów holomorficznych z CXXVI. Nie utożsamiamy tych dwóch rodzajów ograniczenia.

**Granica odbioru.** Sprawdzono użyte przejścia macierzowe w A1 pod podanymi danymi skalarnymi. Nie jest to dowód wszystkich osłon skalarnych w wymienionych źródłach ani niezależna recenzja. W szczególności kontrola zbliżających się siodeł w CCXI §4 wymaga innej drogi niż stosowanie LIII z malejącą krzywizną.
