# Alfa XCIII · dolna granica na dodatnim brzegu i szeregi bez warunku odstępów

17 grudnia 2026 · [Punkty 2, 4 i 5](STATUS.md#kolejnosc) · [Próg](ALFA_LXXXIX.md) · [Kontur](ALFA_XC.md) · [Wybór](ALFA_XCII.md)

**Projekt twierdzenia, zależny od analizy konturu.** Przyjmujemy XXXV §1 dla nieskończonego szeregu, $0<k<1/2$, i wcześniejsze przesłanki analityczne z LXXIX oraz XC. Nie zakładamy (35.2), chyba że zaznaczono inaczej. Utrzymujemy $E_r=k(m_f(r)-2r)\log r/(2r)$ oraz $B_k=\max(0,P(1-k)-1)$. Rozróżniamy dwa przypadki.

1. W klasie [LXXXII](ALFA_LXXXII.md) z (80.1) i $-\log w_n/u_n\to\infty$ używamy jej profilu $M(r)$.
2. Przy (91.5) bez zadanego podziału i bez warunku na odstępy używamy $\widetilde M(r)$ ze wzoru (77.5) po podziale przy $1/r$ z XCI §3. W (78.2) stosujemy wspólne $d_0$. Jeżeli istnieje podział z końca XCI, można tu wrócić do jego $M(r)$.

Oznaczmy odpowiedni profil przez $M_0$. W obu przypadkach na każdym podciągu z $M_0(r)\to c>0$ projekt daje
$$
 E_r\longrightarrow c.
\tag{93.1}
$$
Obejmuje to $c=B_k>0$. Przy $c=0$ zachowujemy (35.2). W szczególności
$$
 \boxed{m_f(r)=2r+\frac{2r}{k\log r}\big(M_0(r)+o(1)\big)}
\tag{93.2}
$$
gdy $0<k<1-2/\pi$ lub przy (35.2), a także przy $\liminf M_0>0$.

## 1. Porównanie klas i górna granica

W drugim przypadku przy ocenie poziomów $q\sim r$ trzymamy podział wybrany dla $r$. Nie porównujemy dwóch różnych podziałów przy progach $1/q$ i $1/r$. Przy stałym podziale argument LXXVII §3 daje zmianę profilu $o(1)$ po zamianie $\log r,r$ na $\log q,q$ dla tych samych indeksów. W (79.1) wystarcza (91.4) zamiast (78.5). Przy $u>\log r$ wszystkie pominięte wagi na środkowym przedziale mają $\Re(z+u)\ge cL$ na wysokości $P-\delta$ jak na końcu LXXIX §2. To dowodzi górnej granicy w tym samym zakresie przesłanek. Przy $c=0$ stosujemy również LXXXI §4 z tym podziałem.

W pierwszym przypadku na użytek dolnego oszacowania rozdrabniamy początek szeregu. Dla $T=\log q$ wybieramy $U_q\to\infty$, $U_q=o(T)$ przy czym iloraz $U_q/T$ zmniejszamy na tyle wolno, aby przy $u_n>U_q$ było $w_n\le q^{-2}$ oraz $e^{-u_n^2}\le q^{-2}$. Istnienie wynika z $-\log w_n/u_n\to\infty$, np. przez kolejne progi $T/j$ dla coraz większych stałych $j$. Przy $u_n\le U_q$ liczba wszystkich wag wynosi $q^{o(1)}$ przez XXXV. Dzielimy tylko tę część przy $1/r$ według XCI. Odstępy od pozostałych grup w zmiennej $u$ są $\ge q^{-o(1)}$, bo $w_n=o(u_{n+1}-u_n)$ dla dużych $n$ przez (80.1). Również duża luka obejmująca sam punkt cięcia nie szkodzi. Przy $U_q<u_n\le x_{\max}T$ liczba grup wynosi $q^{o(1)}$ z (80.1), a $N_n\le q^\eta$ dla pewnego $\eta<1/2$ w (78.4). Mamy (78.6) z jednym $a<1/2$ dla tych grup. Przy (78.3) liczność poszczególnych grup nie wchodzi do $N_n$. Rozdrobnienie zmienia profil o $o(1)$, gdyż $R_k(u_n/T)\le B_k+o(1)$ na początku, koszt jest nieujemny, a $B_k$ stale należy do maksimum. Zatem w obu przypadkach mamy dokładnie dane z XCII §1.

## 2. Najwyższy próg i odległość od końca

Ustalmy $0<4\eta_0<c$ i weźmy
$$
 q=\left\lfloor r+\frac{(c-3\eta_0)r}{k\log r}\right\rfloor .
$$
Na małym przedziale czasów z XCII bierzemy maksimum progów (89.3). Stałą $x_{\max}<1$ dobieramy blisko 1 tak, by objąć wszystkie karty z XC oraz wszystkie możliwe wartości profilu co najmniej $c/2$ poza samą stałą $B_k$. Dla karty z $X$ bliskim 0 wystarczy osłona z XC §1, gdyż $C$ pozostaje dodatnie. Koszty poza prostokątem odrzucamy zgodnie z (89.3). Maksimum zbiega jednostajnie do $c$. Na zwartych zakresach $x>0$ wynika to z (77.5) i (89.4). Przy $x\to0$ nie może przekroczyć $B_k+o(1)$, a dowolna ustalona dalsza waga ma w końcu własną grupę i daje próg $Pd-1+o(1)$. To ostatnie zapewnia potrzebną dolną granicę, gdy $c=B_k>0$.

Ważniejszy jest mocniejszy wniosek. Jeżeli zwycięzca ma $x_0\to0$, to **$u_0\to\infty$**. Inaczej na podciągu wygrywałaby ustalona waga. Bierzemy następną ustaloną wagę o większym $u$. Obie mają ograniczone koszty, wkład $b'$ wynosi $O(T^2/q)$. Zbieżność z pierwszą pochodną w (89.3) i (89.5) pokazuje, że różnica progów to $(Pd/2+o(1))\Delta u/T>0$, sprzeczność. Ten argument korzysta z nieskończoności szeregu. Dla skończonych sum właściwy jest osobny wybór poziomu w XLI.

## 3. Amplituda po przejściu do całkowitego rozmiaru

Wybieramy $\theta_*$ według XCII. Dla drugiego rodzaju grup używamy bezpośrednio $\theta_0$ z tamtej notatki. Przy $L_*=L(q,\theta_*)$ i wygrywającym progu $C_*$ bierzemy
$$
 p=\lfloor q(1-C_* /(kL_*))\rfloor,\qquad m=2q .
$$
Mamy $1\le p\le r$ dla dużych $r$. Zmiana $C$ wynosi $O(L/q)$, a rzeczywiste wykładniki zmieniają się o $O(1)$ przez (89.2) i (79.2). Zmiana względna argumentu amplitudy wynosi $O(L/q)$. Dla pierwszego rodzaju trzymamy całą sumę z (92.2) na jednej drodze, dla drugiego używamy (78.6), (80.6) i (80.7). Przy połączeniu grup na granicy dwóch części XC zaliczamy je wszystkie do części zwycięzcy. Można to zrobić z zapasem, gdyż w §1 XC próg $\rho$ można przesunąć o $o(1)$, zachowując obie nierówności ze stałym zapasem.

Dla pierwszego rodzaju użyjmy okna $|\theta-\theta_*|\le q^{-1+1/32}$. Po zaokrągleniu i zmianie czasu koszt we wszystkich rzeczywistych działaniach wynosi $O(q^{1/32})$. W (92.1) zachowujemy ubytek co najmniej $q^{1/16}/2$ poza połączoną grupą, a przy konkurentach drugiego rodzaju koszt z (78.6) pochłania ich silniejsza luka. Wartość amplitudy po pomnożeniu przez $e^{D_0}$ ma w środku logarytm modułu $O(q^{o(1)})$ przez (92.3) i (92.5). Na obu oknach gaussowskich, a nawet do przyrostów $q^{-7/20}$ w obu parametrach lokalnych, zmienia się o czynnik $1+O(q^{-1/11})$ przez (92.5). Poza nimi osłona (92.3) kosztuje najwyżej $O(q^{1/8+o(1)})$ w logarytmie i jest pochłaniana przez ubytek $cq^{3/10}/L$ z XC §5 lub LIII. Przy karcie końca używamy $z_u'(w)=O(1)$, a przy LIII argument amplitudy zależy tylko od zmiennej lokalnej $t$. Na krótkim przedziale, gdzie porównujemy działanie względem siodła, logarytmiczna pochodna amplitudy po czasie jest $O(q^{1/3})$ przez ostatnie zdanie dowodu (92.5).

Dla drugiego rodzaju zachowujemy okno $A q^{a-1}\log^3 q$ z $a<a'<1/2$ z LXXX. Przyrost względny argumentu w oknie i na odcinkach Gaussa wynosi $O_{\log}(q^{-1/2})$. Względny błąd wielomianu jest $O_{\log}(q^{a'-1/2})$ przez (80.6). W większym stałym otoczeniu siodła koszt ilorazu wielomianów wynosi co najwyżej $\exp(Cq^{a'}(|\Delta t|+|\Delta w|))$. Poza promieniem $q^{-1/2}\log^2 q$ pochłania go połowa kwadratowego spadku w odpowiedniej zmiennej. W (78.6) reszta jest pomijalna względem (80.7) na całym tym otoczeniu. Na pozostałych częściach obowiązuje koszt $O(q^a\log q)$ wobec luki $q^{1-e-o(1)}$ lub zaniku z XC. Zmiana czasu nie narusza tych osłon. Początkowy logarytm modułu po usunięciu kosztu $D_0$ jest $O(q^a\log q)$, a pochodna logarytmiczna wielomianu jest $O(q^{a'})$ w oknie.

## 4. Dwa znaki

Na podciągu stosujemy odpowiednią kartę. W (90.4) lub (61.4) z jądrem wstawiamy wybraną amplitudę, w drugim rodzaju jej wielomian. Oznaczmy tę wielkość modelową przez $Z$. Oprócz wykładnika i amplitudy pozostałe czynniki mają logarytmy modułów $O(\log q)$ i pochodne logarytmiczne co najwyżej wielomianowe w $\log q$ przez (89.1), §5 XC i stały obwód XVIII. Przy $\liminf x_0>0$ otrzymujemy (81.2) i $\beta$ oddzielone od 0. Przy $x_0\to0$ stosujemy (89.7). W obu przypadkach
$$
 -\partial_\theta\log |Z|\asymp q x_0/L,\qquad
 -\partial_\theta\arg Z\asymp q x_0,\qquad
 \beta\asymp x_0,\qquad L\beta\to\infty .
\tag{93.3}
$$
Ostatni wniosek jest z §2. W środku okna logarytm modułu ma osłonę z §3 z dodatkowym $O(\log q)$. Ruch na połowie okna przekracza tę osłonę, dla drugiego rodzaju dzięki $x_0 L\to\infty$. Osiągamy moduł 1 i w odległości $O(1/(qx_0))$ dwa czasy o argumentach 0 i $\pi$ modulo $2\pi$. Logarytm modułu zmienia się o $O(1/L)=o(\beta)$.

Przy obu czasach wariacja po wyłączeniu jądra diagonalnego jest ograniczona, pozostałe części poza oknami Gaussa mają osłonę mniejszą od każdej potęgi $q^{-1}$. Z (23.3) na odległościach $\gtrsim(\log q)^{-8}$ i rozwinięcia XVIII §3 jak w (54.5) mamy
$$
 \frac{\det M}{\det M^\circ}=|1+Z|^2-\beta^2|Z|^2+o(\beta^2).
\tag{93.4}
$$
Rzeczywiście wszystkie błędy w §3 na odcinkach Gaussa są potęgowe z ewentualnymi logarytmami. Przy porównywaniu wierszy i kolumn odcinki między argumentami pozostają w otoczeniu siodła o promieniu $O_{\log}(q^{-1/2})$ z odległością od $K$ co najmniej $c/L^2$ na karcie końca. Dla obu skupień masa jest $O(1)$, bo odwrotność jądra diagonalnego jest ograniczona. Po czynnikach logarytmicznych błędy są nadal $o(L^{-2})$. Zatem jeden iloraz jest dodatni, drugi ujemny. Macierz odniesienia przy ustalonych $p,q$ jest rzeczywista, ciągła i odwracalna przez XC §1 i (36.6). W jednym z tych czasów $T_{p,m}<0$. Jak w LIV wyklucza to $m_f(r)\le2q$. Zmniejszając $\eta_0$ dostajemy (93.1).

**Konsekwencja w pierwszej klasie.** Gdy $C_*=B_k>0$ w (82.2), mamy $M(r)\to B_k$ przez LXXVII §3, a zatem $E_r\to B_k$. Nie ma wtedy dodatkowego warunku gęstości. Dla $C_*>B_k$ pozostaje (82.3). Przy $C_*=0$ stosujemy (35.2).

**Do audytu.** Zależność od XX.2 i XXIII oraz XC jest istotna. W szczególności znak w (93.4) wymaga błędu mniejszego od $\beta^2$, zwykłe $o(1)$ nie wystarcza. Nie przenosimy tego wyniku automatycznie na dowolną liczbę wykładniczo gęstych grup.
