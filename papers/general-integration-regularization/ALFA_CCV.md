# Alfa CCV · dokładna granica kosztu metody interpolacyjnej

17 grudnia 2026 · [A2 i część A6](ARCHIWUM_A.md) · [Bloki](ALFA_CLXXVI.md) · [Test](check_alfa_ccv.py)

**Wynik.** Sprawdzamy (176.2)–(176.4) ilościowo i dowodzimy odwrotności dla metody odzyskiwania dowolnych danych jednego bloku. Ustalamy $J\Subset(0,1)$, $T=\log r$, $R=r/T$, $h=T^{-2}$. Wszystkie liczności uwzględniają powtórzenia. Oznaczamy lewą stronę (176.1) przez $S_J$. W osłonach górnych używamy większego stałego przedziału $J'$ obejmującego z zapasem potrzebne cięcia i ich otoczenia z CLXXVI. Przyjmujemy $S_{J'}=o(R)$.

## 1. Cięcia i dane Hermite'a

Niech $\Delta=1/\lceil T^2\rceil\in[h/2,h]$. Dla każdego środka cięcia $s$ uśredniamy po $|s'-s|\le\Delta/6$. Przy $|s-y|\ge h$ mamy $|s'-y|\ge5|s-y|/6$. W drugim przypadku całka średnia $\log(2/|s'-y|)$ jest największa dla węzła w środku odcinka, bo funkcja maleje z odległością. Wynosi tam $1+\log(12/\Delta)$. Zatem dopłata wobec obciętego logarytmu jest najwyżej $1+\log 12$. Liczność $N$ na $J'$ spełnia $N\log2\le S_{J'}$. Dla każdego cięcia można wybrać punkt z potencjałem $\le C_J S_{J'}+1$ jak w (176.2). Węzły na $J'$ poza lokalnym zakresem wyboru, dla cięć blisko $J$, kosztują po $O_J(1)$. Przy wyłączeniu do ćwierci długości odcinka wystarcza dwukrotna średnia. Sumy są nieujemne. Nie mnożymy kosztu przez liczbę cięć, gdyż każdy punkt wybieramy oddzielnie. Nie gwarantujemy przerwy $2/r$ przy dowolnej liczności.

Szerokość bloku wynosi co najwyżej $4h/3$. Przy środku $\xi$ mamy $|x_i-\xi|\le 2h/3$ i $n_B\log(2/h)\le S_{J'}$. Dla funkcji $H$ o normie $M$ na dysku $4h$ współczynnik Newtona stopnia $l$ ma z całki na okręgu promienia $3h$ osłonę $3hM/(2h)^{l+1}$. Ta sama całka obsługuje bieguny wielokrotne. Suma modułów współczynników iloczynu Newtona w bazie potęg $x-\xi$ jest najwyżej $(1+2h/3)^l$. Po zsumowaniu
$$
 |\Lambda_B(H)|\le M L_B \exp(C n_B\log(2/h))
 \le M\exp(-D_B+C S_{J'}+O(T)).\tag{205.1}
$$
Tutaj $L_B,D_B$ są z (176.3). Przejście od $L_B$ do $e^{-D_B}$ kosztuje $\exp(O(T))$ przez wielomianowy wzrost z XXXV. Zmiana $a\mapsto x$ jest trójkątna na danych pochodnych z przekątną $(Ta)^{-d}\ne0$ dla rzędu $d$, więc odtworzenie pochodnych w $x$ wystarcza. Nie ma odwrotności odstępu w jednym bloku.

## 2. Projekcja i odzyskanie wybranego momentu

Dla danych $H_*$ na dysku $4h$ i danych zerowych w innych blokach bierzemy prostokąt z CLXXVI §3. Cały prostokąt jest w dysku $2h$. Na bokach pionowych suma logarytmów odwrotności odległości do węzłów jest z góry ograniczona przez $C_J S_{J'}+1$ z §1. Na poziomych wystarcza $S_{J'}$, bo moduł różnicy jest co najmniej maksimum z $h$ i odległości rzeczywistych. Te same osłony działają dla każdego prefiksu listy przez nieujemne majoranty. W całce Newtona okrążamy tylko wybrany blok. Zewnętrznym węzłom odpowiadają zerowe dane, także dla pochodnych. W każdym ustalonym dysku $|x|\le K$ iloczyny Newtona kosztują najwyżej $(K+1)^N$. Po zsumowaniu otrzymujemy jeden interpolant $P$ o normie
$$
 \|P\|_K\le\|H_*\|_{4h}\exp(C_{J,K}(1+S_{J'})).\tag{205.2}
$$

Jeżeli $W=e^{\mathcal P}V$ z [CXXXI](ALFA_CXXXI.md), $|\mathcal P_x|\le Cq$, $|V|+|1/V|\le e^{CT}$ i $q\asymp r$, wybieramy $l$ realizujące $L_*$ i zadajemy
$$
 H_*(x)=(x-\xi_*)^l e^{\mathcal P(\xi_*)}/W(x).
$$
Norma kosztuje w logarytmie $O(T+qh)=o(R)$. Z reguły Leibniza i (205.2)
$$
 \left|e^{D_*-\mathcal P(\xi_*)}\sum_B\Lambda_B(WP)\right|=e^{D_*}L_*\ge1.
$$
Nie korzystamy z dolnej granicy pojedynczego współczynnika. Taki wybór wymaga niezerowości $V$ na dysku.

## 3. Ruch dróg

Precyzujemy zależność od [CXXII](ALFA_CXXII.md) i [CXLVI](ALFA_CXLVI.md). Używamy lokalnych holomorficznych kart z dwiema stratami kwadratowymi $c(R t_1^2+q t_2^2)$ w rzeczywistych parametrach oraz analitycznymi mnożnikami ograniczonymi z pochodnymi na większym otoczeniu. Na dysku $4h$ zmiana logarytmu wagi wynosi najwyżej $4Th=4/T$. W przesunięciu z zamrożeniem czasu dochodzi $O(1/T)$ od parametrów jak w CXLVI. Współrzędne lokalne zmieniają się najwyżej o $\delta=C/T$ przez ograniczone pochodne kart. Dla każdej skali $L=R,q$ zmiana części kwadratowej kosztuje najwyżej
$$
 C L(\delta |t_i|+\delta^2+\delta t_i^2)
 \le (c/2)L t_i^2+C' L\delta^2 .
$$
Ostatni krok wynika z nierówności Younga i dostatecznie dużego $T$. Na boku co najmniej jedno $|t_i|$ jest oddzielone od zera. Działanie centralne bierzemy przy aktualnym czasie, zmiana w samym $x$ kosztuje $O(qh)$. Zatem dla różnicy całek na drogach ruchomej i zamrożonej, z jednym testem w tej samej współrzędnej fizycznej, (205.1) daje osłonę
$$
 \exp\{\Re\mathcal P(\xi_B)-D_B-c'R+
 O_J(S_{J'}+T+q/T^2)\}.
$$
Stosujemy interpolację **do całej holomorficznej różnicy**, wraz z końcami dróg. Na nieruchomej drodze stosujemy ją do integrandu. Pochodne parametrów nie działają na osobne dowolne wartości testu przypisane poszczególnym wagom. Sumowanie po blokach dodaje najwyżej $O(T)$ w logarytmie. To sprawdza przeniesienie kosztu przy wskazanych wejściach lokalnych. Weryfikacja samych kart i ich dopuszczalności na rzeczywistym konturze pozostaje w A1.

## 4. Odwrotność dla tej metody

Załóżmy teraz zamiast (176.1), że dla całych bloków na powiększonej karcie każdy pojedynczy blok może otrzymać **dowolne** dane holomorficzne normy 1 w dysku $4h$, przy zerowych danych pozostałych bloków, z interpolantem normy $\le e^{E}$ na $|z|\le 8$, jednostajnie po wyborze bloku. Nie wymagamy konkretnego stopnia. Niech $E\ge0$. Wtedy
$$
 S_J\le C(E+\log(2/h)).\tag{205.3}
$$

Dla bloku o $n$ węzłach z powtórzeniami przepisujemy $((z-\xi)/(4h))^{n-1}$. Różnica dzielona rzędu $n-1$ na całej liście tego bloku wynosi $(4h)^{1-n}$. Dla interpolantu ta sama różnica na okręgu $|z|=4$ ma moduł $\le4e^E/3^n$. Wynika $n\log(2/h)\le C(E+\log(2/h))$.

Ustalmy $s\in J$ i wybierzmy najbliższy węzeł $y$ z $J$ (przy pustej liście wynik jest oczywisty). Zadajemy stałą 1 na jego bloku. Interpolant ma zera z pełnymi krotnościami na pozostałych blokach. Dzielimy go przez iloczyn $(z-x_i)$ po wszystkich zewnętrznych węzłach z $J$. Na okręgu $|z|=8$ każdy czynnik ma moduł $\ge7$. Z zasady maksimum po podstawieniu $z=y$ mamy
$$
 \sum_{i\ {\rm poza\ blokiem}}\log(7/|y-x_i|)\le E.
$$
Ponieważ $|y-x_i|\le2|s-x_i|$, suma ta dominuje wkład zewnętrzny do (176.1). Własny blok kosztuje najwyżej $n\log(2/h)$ z poprzedniego akapitu. Dowodzi to (205.3).

**Znaczenie dla A6.** Dla $a_j=j^\delta$, $0<\delta<1$, w przedziale $[\sigma_1,\sigma_2]\Subset(0,1)$ z $\sigma_2>\delta$ liczność jest rzędu $r^{\sigma_2/\delta}$. Już jej iloczyn z $\log2$ przekracza skalę $R$. Z (205.3) wynika niemożliwość jednolitej projekcji (205.2) z kosztem $e^{o(R)}$ na każdym ustalonym dysku. Sama ta przeszkoda dotyczy projekcji dowolnych danych. [CCXXVI](ALFA_CCXXVI.md) wykorzystuje szczególny ogon i jeden test, a [CCXXVII §4](ALFA_CCXXVII.md) bada przedłużenie wzoru na profil poza (176.1).
