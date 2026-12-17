# Alfa LXXXVI · próg z dokładnego działania i błąd mniejszy od każdej poprawki logarytmicznej

17 grudnia 2026 · [Punkty 2 i 4](STATUS.md#kolejnosc) · [Wybór](ALFA_LXXX.md) · [Znak](ALFA_LXXXI.md) · [Zastosowanie](ALFA_LXXXVII.md)

**Projekt wzmocnienia.** Przyjmujemy LXXVIII, (80.1), $-\log w_n/u_n\to\infty$ z dopuszczeniem $w_n=0$ oraz analityczne przesłanki LXXIX–LXXXI. Ustalamy $\eta>0$. Na rzędach z $M(r)>B_k+6\eta$ definiujemy poniżej rzeczywisty próg $q^\#$ z części rzeczywistych dokładnych działań siodłowych przy zerowym czasie. Dla pewnego $\delta>0$ niezależnego od tych rzędów otrzymujemy
$$
 m_f(r)=2q^\#+O(r^{1-\delta}).
\tag{86.1}
$$
Nie oznacza to dokładności jednego całkowania. Próg wymaga rozwiązania równań z LII i skończonego maksimum. W szczególności nie zastępujemy w nim działania jego granicą (77.1).

## 1. Definicja i jednoznaczność

Piszmy $t_r=\log r$ i weźmy stały prostokąt $K\times[0,b_{\max}]$ jak w LXXX §1. Wybieramy go z zapasem tak, aby obejmował wszystkie $(u_n/t_r,kt_r D_n/(2r))$ dające w (77.5) co najmniej $B_k+2\eta$. Możemy go powiększyć zgodnie z LXXX, aby objąć także zakres kart $I_0$ przy $\theta$ bliskim 0 i $C$ w rozważanym zakresie. Jeżeli potrzeba kilku kart parametrów granicznych, bierzemy skończone pokrycie. Duże $b$ pomijamy przez jednostajną osłonę $G_q$ na zwartych zakresach. Zbiór indeksów w prostokącie ustalamy według $r$ i **nie zmieniamy podczas zmiany $q$**. Bierzemy
$$
 \begin{aligned}
 P(q)&=\max_n C_q\left(u_n/\log q,\ k(\log q)D_n/(2q),0\right),\\
 C_r(q)&=kL(q,0)(1-r/q),\qquad C_r(q^\#)=P(q^\#).
 \end{aligned}
\tag{86.2}
$$
Litera $P(q)$ jest tu wartością maksimum, bez związku z oznaczeniem $\pi/2$ w LII. Dopuszczamy ciągłe $q$ w funkcjach skalarnych. Współrzędne przy $q$ mogą wyjść nieznacznie poza prostokąt, więc w równaniu (80.2) stosujemy większy zwarty zbiór we wnętrzu dziedziny.

Na przedziale $q=r+(M(r)\pm\eta)r/(k t_r)$ wraz z wnętrzem mamy $P(q)=M(r)+o(1)$ przez (80.2), równomiernie po indeksach. Każdy próg w maksimum ma ograniczoną pochodną po $\log q$. Wprost w (79.2) przy $\theta=0$ mamy $\partial_{\log q}L=L/(1+L)$, zmiana $u_n/L$ jest $O(1/L)$, pochodna $kLD_n/(2q)$ jest ograniczona, a $G_{q,C}$ oddzielone od zera. Zatem $P$ jest jednostajnie lipschitzowskie w $\log q$, nawet przy zmianie maksymalizatora. Pochodna $C_r(q)$ po $\log q$ wynosi $k t_r(1+o(1))$. Na końcach różnica ma przeciwne znaki. Jest dokładnie jedno rozwiązanie i zależy ono tylko od kandydatów z zapasem nad $B_k+2\eta$. Zmiana prostokąta z zachowaniem zapasu nie zmienia wyniku dla dużych $r$.

## 2. Czas malejący z rzędem

Dowód LXXX §2 jest jednostajny na przedziale $[0,\theta_b]$ dla małego stałego $\theta_b>0$. Funkcje graniczne są analityczne także przez 0, gdyż $x$ jest w zwartym podprzedziale $(0,1)$, a odniesienie dotyczy siodła przy $X>0$. W (80.4) wybieramy jeden rząd $m_0\ge1$ dla tego przedziału. Miara czasów, gdzie jakiekolwiek dwa progi różnią się o co najwyżej $q^{-1/4}$, jest $O(q^{-1/(4m_0)+o(1)})$ przez dowód z różnicami dzielonymi.

W (80.6) przyjmijmy zamiast $L_q^*$ wartość $\omega\log q/2$ z (78.6). Wtedy błąd wielomianu jest nadal pomijalny względem (80.7). Przez ten sam dowód miara złych czasów jest ograniczona przez sumę
$$
 O(q^{a-2+o(1)}+q^{a-a'+o(1)}+q^{-\omega/4+o(1)}).
$$
Tu $a<a'<1/2$ i $\omega>0$ ustalamy na całym prostokącie. Nierówność (80.5) i jej stała obowiązują do $\theta=0$. Wybieramy
$$
 0<d<\min(1/8,1/(8m_0),(a'-a)/2,\omega/8).
$$
Łączna miara wyjątków jest $o(q^{-d})$. Można wybrać dobry czas w środkowej połowie $[q^{-d},2q^{-d}]$. Wszystkie progi zmienią się od zera co najwyżej o $O(q^{-d})$ przez (80.2). Okno (81.1) mieści się w dodatnich czasach. Przy wyborze czasu nie odejmujemy długości okien odległych od siebie, wystarczy jeden dobry środek. Argument (81.1)–(81.2) obejmuje późniejsze przesunięcia.

## 3. Obie strony minimum

Bierzemy $q_+=\lceil q^\#+r^{1-d}\rceil$, $q_-=\lfloor q^\#-r^{1-d}\rfloor$. Z §1 luki $C_r(q_+)-P(q_+)$ i $P(q_-)-C_r(q_-)$ są co najmniej $c t_r r^{-d}$. Na dole stosujemy §2 do $q_-$. Zmiana progów i $C_r$ z czasem kosztuje $O(q_-^{-d})$, więc zaokrąglony rozmiar z LXXXI §1 jest $\le r$. Luka $q_-^{-1/4}$ między grupami nadal daje spadek $c q_-^{3/4}/L$ i dominuje nad kosztami $O(J\log q_-)$. Dwie fazy z LXXXI otrzymujemy we wnętrzu. Kontur z LXXIX działa przy $\theta\to0$, gdyż poruszamy go nad dodatnim $X_m$ i na początkowym odcinku potrzebujemy wyłącznie wartości rzeczywistych jak w LXII §1. Dostajemy $m_f(r)>2q_-$.

U góry rozważamy ewentualne zera dla $p\le r$ na poziomie $2q_+$. Dla granicy czasu $\theta_0\in(0,1)$ w §3 LXXIX mamy ścisły zapas dzięki (77.2), choć stała luka w poziomie znikła. Dla $\theta\to1$ działa ta sama redukcja XXXVIII §4. Pozostaje $\theta\to0$ i $C$ ograniczone. Przy $p$ mniejszym od $r$ mamy $kL(q_+,0)(1-p/q_+)\ge C_r(q_+)$. W (79.2) w zerze dostajemy $H_n\le-c q_+^{1-d}$ dla bliskich kandydatów, bo $G_{q,C}\le-c$ i $L\sim t_r$. Przy małym czasie $H_n$ maleje dla tych samych $q,p,n$ przez (77.2) i obliczenie pochodnej części wykładniczej w (81.2). Dla indeksów z zapasem stałym stosujemy (79.4). Dla pozostałych koszt $O(J\log q_+)$ po (79.4) jest mniejszy od uzyskanego ubytku. Wariacja dąży do zera szybciej niż każda potęga $1/q_+$. W konsekwencji wszystkie znaki są ścisłe przez LXXIX §3, co daje $m_f(r)\le2q_+$. To dowodzi (86.1) z $\delta=d$.

**Ograniczenia.** Nie stosujemy tego wzmocnienia do wykładniczo gęstych środków z LXXXV ani przy styku z $B_k$. Potęgowy błąd zależy od jednostajności osłon w LXXIX, skończonego rzędu w (80.4) i małości reszty (78.6). Nie podajemy efektywnej wartości $\delta$ ani rzędu początkowego.
