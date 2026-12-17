# Alfa CXXXIX · profil przy gęstej części i rzadkich dodatkowych grupach

17 grudnia 2026 · [Kryterium](ALFA_CXXXIV.md) · [Wybór funkcjonału](ALFA_CXXXVI.md) · [Przykład](ALFA_CXXXVIII.md) · [Oscylacje](ALFA_CXL.md)

**Twierdzenie CXXXIX.1, projekt.** Zachowujemy szereg z (78.2) i przesłanki analityczne CXXXIV. Podzielmy całe grupy na dwie listy $D$ i $L$. Litera $D_i$ nadal oznacza koszt. Na liście $D$ przyjmujemy warunki (134.1), (134.4) i izolację (134.2) dla wybranego podciągu, z parametrami **samej listy**
$$
 \Gamma_D=\liminf_{i\in D}\frac{\log(1+D_i)}{u_i},
 \qquad 0<s=1/\Gamma_D<\sigma_k,\qquad c_D=R_k(s)>0 .
$$
Izolację wystarczy sprawdzić wobec pozostałych grup listy $D$. Na liście $L$ wymagamy tylko, by od pewnego miejsca stosunek kolejnych położeń $u$ był co najmniej $1+\gamma$ ze stałym $\gamma>0$. Obie listy spełniają wspólne warunki (78.2), w tym ograniczenie liczności każdej grupy. Nie wymagamy dodatniości oddzielnych sum, tylko całej funkcji. Wtedy dla profilu (77.5) **wszystkich** grup
$$
 \boxed{ E_r=M(r)+o(1)=\max(c_D,M_L(r))+o(1), }\tag{139.1}
$$
gdzie $M_L$ stosuje (77.5) do listy $L$. Nie zakładamy zbieżności $M_L$. Dopuszczamy dodatkowy kandydat o koszcie porównywalnym z $r/\log r$.

## 1. Redukcja do skończonego porównania

Z LXXVII i dowodu wystarczalności LXXXII §2 mamy $M_D(r)\to c_D$. Ponieważ maksimum obu profili jest pełnym profilem, pozostaje dolna osłona na wyznaczniku. Górna jest z (79.1).

Weźmy dowolny ciąg z $M(r)\to c\ge c_D>B_k$ i ustalmy $0<6\eta<c_D-B_k$. Używamy $q,T,R$ z CXXI dla $c$. Rozpatrujemy
$$
 x_i=u_i/T,\qquad b_i=kTD_i/(2q).
$$
Przechodzimy do podciągu. Wszystkie istotne położenia są w jednym zwartym podprzedziale $(0,1)$ przy małych dodatnich czasach. Istotnie na końcach $R_k$ ma wartości $\le B_k$, a przy dodatnim $C$ bliskim $c$ mamy $S=(1-\theta)C>0$ i $1+S>P(1-k)(1-\theta)$ z zapasem. To są dwa warunki używane z (44.2) według LIII §1. Dobieramy zakres nieco większy niż karty bez zewnętrznego ubytku w LXXIX §2, również z zapasem wokół $s$. Na nim $b_i$ powyżej dużej stałej można pominąć przez (79.2). Na granicy $x\to1$ w profilu skalarnym wystarcza samo $R_k(x)\to0$.

Lista $L$ ma w tym zakresie ograniczoną liczbę położeń przez warunek ilorazów. Po wybraniu dalszego podciągu możemy założyć stałą liczbę, granice $x_i\to x_j^0$, $b_i\to b_j^0\in[0,\infty]$ i odrzucić nieskończone koszty znormalizowane. Graniczne położenia z listy $L$ są różne. Dla listy $D$ przy $x_i>s$ oddzielonym od $s$ koszt dominuje, a do $s$ mamy maksimum $B(s,0,\theta)$ przez LXXXV §1 i osiągalność z lewej. Ta ostatnia wynika z (134.4), jak w CXXXVI §1. Na małym przedziale czasów bierzemy zatem maksimum skończonej rodziny
$$
 B(s,0,\theta),\qquad B(x_j^0,b_j^0,\theta)\quad(x_j^0>s).
 \tag{139.2}
$$
Przy $x_j^0<s$ mamy ścisłą stratę, a przy $x_j^0=s$ możliwy jest tylko duplikat pierwszego progu lub niższa wartość. Maksimum (139.2) w zerze wynosi $c$ przez (77.5), $q/r\to1$ i ciągłość przy ograniczonych $b_i$.

Dwie różne funkcje w (139.2) nie są identyczne, jak w (80.4). Dla większego $x$ w granicy $\theta\uparrow(1-x)^{1/k}$ mamy $v\to\infty$, $\alpha\to0$, $l/v\to\infty$ i $B\to-\infty$, podczas gdy druga funkcja ma granicę skończoną. Przez analityczność wybieramy mały stały zamknięty przedział dodatnich czasów $I$ z **jednym** zwycięskim progiem $C_b(\theta)>c-\eta$ i stałą luką do pozostałych. Remis przy $\theta=0$ nie przeszkadza. Używamy $P,C_a,\lambda_a$ z CXXVII dla tego $I,C_b$.

## 2. Wygrywa część gęsta

W małej karcie wokół $s$ pozostają grupy listy $D$ i co najwyżej jedna grupa z $L$ z $x_i\to s$. Jeżeli jej koszt znormalizowany dąży do dodatniej liczby lub nieskończoności, możemy ją odrzucić z wykładniczym zapasem. Jeżeli $b_i\to0$, zachowujemy ją w sumie. Nie jest potrzebny żaden odstęp między nią a wybraną grupą z $D$.

Istotnie w dowodzie CXXXII–CXXXIII z modyfikacją CXXXVI §1 wybieramy $*$ z $D$ przy ustalonym $\xi>0$. Dodatkowa grupa jest dla dużych rzędów w zakresie $|x_i-s|<\beta\xi$ i nie wchodzi do iloczynu zerującego ani do mianowników w (132.3). Na niej działa osłona z pierwszej potęgi i (131.5). W (127.3) i (129.2) mamy dla jej położenia zmianę $o(1)$ w skali $R$. Osłony pozostają jednostajne przed wyborem wolno zanikającego $\delta$. Poza kartą wszystkie pozostałe grupy mają stałą stratę w skali $R$ przez §1. Stosujemy CXXXIII i dostajemy $m_f(r)>2q$.

## 3. Wygrywa dodatkowa grupa

Oznaczmy wybraną grupę przez $i$, $x_i\to x_0>s$, $b_i\to b$. W małej karcie przy $x_0$ wystarczy zachować tylko ją. Reszta listy $L$ ma zapas przez §1, a grupy z $D$ na karcie mają $D_j\ge q^{1+\lambda}$ dla pewnego $\lambda>0$. Poza kartą lista $D$ ma ścisłą stratę przez wybór zwycięzcy i (79.2). Na karcie przy rzeczywistym czasie mamy
$$
 \frac{\Re\mathcal P(x_i,\theta)-D_i}R
   =\frac2k v(x_0,\theta)\delta(a-P(\theta))+o(1).
 \tag{139.3}
$$
Błąd jest jednostajny po $0\le\delta\le\delta_1$. Uwzględniamy pełny koszt także wtedy, gdy $b>0$.

Dla $a=1$ i $\theta=\theta_b+z/T$ z CXXXI stosujemy do jednej grupy
$$
 I_z(g)=e^{D_i-\mathcal P(x_i,\theta)}\Lambda_i(Wg).
$$
Norma jest $\le e^{o(R)}$ na stałym dysku przez (131.5). W (130.4) środkiem testów jest $x_i$, a stały czynnik $e^{D_i}$ można włączyć do funkcjonału. Pochodną fazy kontroluje (95.1). Odtwarzamy CXXXII §2 bez iloczynu, czyli z $P(x)=1$ w interpolacji. Prostokąt $\mathcal B$ wystarczy wziąć w odległości $q^{-3}$ od odcinka grupy. Nie ma mianowników od obcych węzłów. Uzyskujemy test o normie $\le e^{o(R)}$ z wynikiem $e^{D_i}b_{i,l}$ o module co najmniej 1. Stąd (130.4) daje $\log\max_z|I_z(1)|=o(R)$ na stałym odcinku rzeczywistym. Z (139.3) i doborem $\delta\to0$ jak w CXXXIII §2 otrzymujemy (129.1) dla ruchomej masy $\Lambda_i(W)$, z $v=v(x_0,\theta)$.

**Błąd na bokach wymaga zachowania kosztu.** Gdy $D_i$ jest rzędu $R$, nie można użyć (133.1) po oszacowaniu pojedynczych wag. Dla rzeczywistych parametrów niech $E(y)$ oznacza różnicę między masą pojedynczej wagi z (131.2) przy $x=x_i+\log(1+y)/T$ a całką tej wagi po prostokącie zamrożonym w $x_i$, przed różniczkowaniem. Na okręgu $|y|=e^{-\gamma_0 u_i}$, $0<\gamma_0<c_0$, oba wyrażenia mają lokalne przedłużenia holomorficzne. Przesunięcie położeń w $u,w$ jest $O(e^{-\gamma_0 u_i})$. Porównanie boków z CXXII §3 daje
$$
 \max |E(y)|\le\exp(\Re\mathcal P(x_i,\theta)-c_3 R+o(R)).
$$
Rzeczywiście $q e^{-2\gamma_0 u_i}=o(R)$ i zmiana działania w środku jest $O(qe^{-\gamma_0 u_i}/T)=o(R)$. Działamy na $E$ pochodnymi z (131.3) **po zsumowaniu przez rozwinięcie w $y$**, jak w (131.5). Na $y^l$ czynnik wynosi $(-1)^l l!b_{i,l}$. Wobec (78.4) kosztuje to $\exp(-D_i+o(R))$ względem osłony na okręgu. Z (139.3) dla $\delta\to0$ błąd wynosi $O(e^{-c_4R})$. Wzór (133.1) jest więc dostępny również przy dodatnim $b$.

Dalej zamrażamy fizyczne prostokąty całej grupy w maksimum. Po usunięciu obrotu z CXXIX §2 mamy w zespolonym dysku $\Re\widetilde{\mathcal P}(x_i,z)-D_i\le o(R)$ przez (139.3) w środku i stacjonarność, bo $x_i\to x_0$. Nie potrzeba znaku $G_x$. Osłona (78.5) przed sumowaniem zapewnia warunek wariacji oraz zapas na przesuwanych bokach, także przy obu parzystościach. Stosujemy CXX, CXXXIII §3 i CXXV–CXXVI, przy $C_b>c-\eta$ oraz (79.4) z (139.3). Znów mamy $m_f(r)>2q$.

Dla każdego ciągu z $M(r)\to c$ możemy zatem na dalszym podciągu wymusić $\liminf E_r\ge c-3\eta$. Stosując argument do ewentualnego ciągu naruszającego tę osłonę o stałą i zmniejszając $\eta$, dostajemy (139.1). Wynik nie podaje tempa w $o(1)$. Do szczególnej kontroli pozostają separacja w (139.2) oraz osłona różnicy dróg z zachowaniem kosztu. [CXL](ALFA_CXL.md) stosuje ten krok do pojedynczych wag, bez różniczkowania grup.
