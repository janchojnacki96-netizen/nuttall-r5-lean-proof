# Lambda XI b. Jedna funkcja, dwa znaki i krótkie okno

26 grudnia 2026 · Λ.F9 · projekt dowodu do recenzji

[Blok Tody](LAMBDA_XI.md) · [Próba stabilności](LAMBDA_XIc.md) · [Test liczbowy](check_lambda_XI.py)

Zamiast badać minimum w rosnącym wymiarze, można sprawdzić jeden z dwóch znaków funkcji jednej zmiennej. Udowadniamy równoważność oraz dokładny wykładnik wzrostu. Oszacowanie tego wykładnika przez zero pozostaje otwarte.

## 1. Co dokładnie znika dzięki parzystości

Używamy $\theta,A,w$ i $b_1=\sup_w|\Im w|$ z XI. Niech $h>0$ będzie **stałe**, niezależne od $u,R$. Z funkcji $H(h)=\sum_{\Re w>0}e^{-hw^2}$ z [X §1](LAMBDA_X.md) tworzymy
$$
 S_h(u)=\sum_{\Re w>0}e^{-hw^2}\cos(uw)
       =\frac12\sum_{A(w)=0}e^{-hw^2+iuw}
       =\sum_{j\ge0}\frac{H^{(j)}(h)}{(2j)!}u^{2j}.
 \tag{1}
$$
Krotności wliczamy wszędzie. Szeregi zbiegają normalnie na zbiorach zwartych dzięki $|\Im w|<1$, gaussjanowi i lokalnemu zliczaniu zer z VII. Funkcja jest parzysta, rzeczywista dla rzeczywistych $u$, a także $\partial_h S_h=\partial_u^2 S_h$. Zatem
$$
 2 B(e^{-hz^2/2}\cos(uz/2))=H(h)+S_h(u).
$$
Rozszerzamy tu $B$ przez sumę na zerach. Nie przyjmujemy, że cosinus mieści się w skończonym bloku X.

Dokładna transformata pełnej theta z XI (3) daje
$$
 \int_{\mathbb R}\theta(v)S_h(u+v)\,dv=0,
 \qquad
 J_h^+(u)=J_h^-(u)=\frac12\int_{\mathbb R}\theta(v)|S_h(u+v)|\,dv,
 \tag{2}
$$
gdzie $J_h^\pm(u)=\int\theta(v)\max(0,\pm S_h(u+v))\,dv$. W każdej eksponencie pojawia się bowiem mnożnik $A(w)=0$. Zamiana sumy z całką jest dozwolona przez $\int\theta(v)e^{|v|}\,dv<\infty$. Równość obu części w (2) nie daje jeszcze ograniczenia ich wspólnej wielkości.

## 2. Strojenie fazy rozstrzyga obie strony naraz

**Twierdzenie.** Dla dowolnego stałego $h>0$ zachodzi
$$
 \boxed{\displaystyle
 \lim_{u\to+\infty}\frac{\log(1+J_h^\pm(u))}{u}=b_1.}
 \tag{3}
$$
Przy $u=4\log R$ wykładnik względem $R$ jest zatem identyczny jak dla maksymalnej straty w X. Wartości obu funkcji nie muszą być równe.

**Dowód.** Dla każdego ustalonego $w=x-ib$, $x,b>0$ o krotności $d$ stosujemy $p_w,Q_w$ z [XI (4)](LAMBDA_XI.md). Dostajemy dokładnie
$$
 Z_w(u)=\int p_w(v) S_h(u+v)\,dv
       =\tfrac d2 e^{-hw^2} Q_w(w)e^{iuw}.
$$
Wybieramy $\varphi=\arg Z_w(u)$. Dwie wagi
$$
 K_\pm(v)=\theta(v)\pm C_w^{-1}\Re(e^{-i\varphi}p_w(v))
$$
leżą pomiędzy zerem a $2\theta(v)$. Po scałkowaniu przeciw $S_h(u+v)$ dają $\pm |Z_w(u)|/C_w$ przez (2). Wobec tego
$$
 J_h^\pm(u)\ge |Z_w(u)|/(2C_w)=c_{w,h}e^{bu}.
 \tag{4}
$$
Nie zakładamy, że ten punkt jest pierwszy albo ma największe odchylenie. Dla granicy górnej wystarcza $|S_h(y)|\le C_h e^{b_1|y|}$ na osi oraz (2). Biorąc kres w dolnej granicy po ustalonych punktach, dostajemy (3). Gdy $b_1=0$, wystarcza sama granica górna.

**Okno.** W (3) możemy ograniczyć całkowanie do $|v|\le V(u)=\frac14\log(2+u)$, gdyż pominięta część dla $u\ge0$ jest co najwyżej
$$
 C_h e^u\int_{V(u)}^\infty \exp(10v-\pi e^{4v})\,dv=O_h(e^{-u}).
$$
Również maksimum każdej z dwóch części znakowych na tym oknie ma wykładnik $b_1$, przez dolne oszacowanie ważoną całką i górne $C_h e^{b_1(u+V)}$. W szczególności jeden znak na dowolnie odległych takich oknach, ograniczony przez stałą potęgę $1+u$, wystarcza do domknięcia DNR. Przy hipotezie Riemanna oba są ograniczone stałą zależną tylko od $h$.

## 3. Zapis bez używania listy zer

Niech $\Lambda_{\rm vM}(p^j)=\log p$ dla liczb pierwszych $p$ i całkowitych $j\ge1$, zaś dla pozostałych liczb niech wynosi zero. Nie jest to parametr teorii Lambda. Wprowadźmy
$$
 E_h(u)=\frac{1}{8\sqrt{\pi h}}
 \sum_{n\ge2}\frac{\Lambda_{\rm vM}(n)}{\sqrt n}
  e^{-(u-\frac12\log n)^2/(4h)}
  -\tfrac12 e^{u+h}.
 \tag{5}
$$
Dla $u\ge0$ mamy jednostajnie $S_h(u)=-E_h(u)+O_h(1)$. Zatem w kryterium okna z §2 można badać sam nadmiar lub sam niedobór w (5). To obie strony tego samego warunku. Przy $u=4\log R$ środek sumy odpowiada $n=R^8$.

**Wyprowadzenie stałych.** Dla $\psi=\Gamma'/\Gamma$ zachodzi
$$
\begin{aligned}
 S_h(u)={}&e^h\cosh u+
 \frac1{8\pi}\int_{\mathbb R}
  (\Re\psi(1/4+ix/4)-\log\pi)e^{-hx^2}\cos(ux)\,dx\\
 &-\frac1{8\sqrt{\pi h}}\sum_{n\ge2}
 \frac{\Lambda_{\rm vM}(n)}{\sqrt n}
 \left(e^{-(u-\frac12\log n)^2/(4h)}
      +e^{-(u+\frac12\log n)^2/(4h)}\right).
\end{aligned}
\tag{6}
$$
W dowodzie [X (3)](LAMBDA_X.md) zastępujemy $g^2$ przez $f(z)=e^{-hz^2}\cos(uz)$. Funkcja jest parzysta, a na pionach pozostaje zanik gaussowski dla ustalonych $h,u$. Z $s=1/2-iz/2$ i symetrii $\xi$ dostajemy
$$
 S_h(u)=\frac1{4\pi}\Re\int_{\mathbb R+2i}\frac{\xi'}{\xi}(s)f(z)\,dz.
$$
Rozkładamy pochodną logarytmiczną na $1/s+1/(s-1)$, $(\psi(s/2)-\log\pi)/2$ oraz $\zeta'/\zeta(s)$. W pierwszych dwóch składnikach przesuwamy do osi. Przechodzimy przez $z=i$ o residuum $2i f(i)$, co wnosi $f(i)$ do wyniku. Na osi część rzeczywista sumy dwóch ułamków znika. W trzecim składniku rozwijamy bezwzględnie zbieżny szereg Eulera na górnej prostej. Każdy wyraz osobno można przenieść na oś, gdzie całka Fouriera gaussjanu daje obie wykładnicze wagi w (6). Szereg wyników zbiega bezwzględnie przez kwadrat logarytmu w wykładniku. Całka z $\psi$ jest ograniczona niezależnie od $u$ przez wzór Stirlinga, a suma ze znakiem plus między $u$ a $\frac12\log n$ jest dla $u\ge0$ ograniczona wartością przy $u=0$. Stąd deklarowana relacja z (5).

**Ile rzeczywiście uzyskujemy.** Rozcinamy (1) przy $\gamma=u$ dla dużego $u$. Wyższe rzędne dają $O_h(e^{-h u^2})$ przez zliczanie zer i $|\Im w|\le1$. Tak samo jak w XI §4 [obszar wolny od zer](https://arxiv.org/pdf/2212.06867#page=2) daje
$$
 |E_h(u)|\le C_h\exp\left(u-\frac{2u}
 {55.241(\log u)^{2/3}(\log\log u)^{1/3}}\right).
$$
Zysk względem $e^u$ jest rzeczywisty, lecz nie wystarcza do kontroli przez potęgę $u$.

## 4. Wersja ze skończoną liczbą próbek

Jeżeli kontrolujemy **moduł**, wystarcza znacznie węższy przedział. Dla $u>e$ niech $N=\lceil u/\log u\rceil$ i
$$
 M_h(u)=\max_{0\le j\le N}\left|S_h\left(u+\frac{j}{uN}\right)\right|.
$$
Wtedy
$$
 \lim_{u\to\infty}\frac{\log(1+M_h(u))}{u}=b_1 .
 \tag{7}
$$
Ten sam wynik zachodzi dla $E_h$ z (5), nawet po zatrzymaniu tylko $n\le\exp(4u)$ w sumie. Dla $n>\exp(4u)$ i punktów próbkowania mamy dla dużych $u$ odległość od $\frac12\log n$ co najmniej $(\log n)/5$. Grupowanie według całkowitej części $\log n$ daje ogon $O_h(e^{-c_h u^2})$. Choć liczba próbek jest mała, sama suma może być bardzo kosztowna.

**Dowód (7).** Górna granica jest natychmiastowa z §2, więc przyjmijmy $D=b_1>0$. Ustalmy dowolnie małe $0<\eta<\min(1,D)$, $m=\lfloor\eta u/\log u\rfloor$. Z siatki bierzemy indeksy $\lfloor jN/m\rfloor$ dla $0\le j\le m$. Ich przesunięcia $x_j$ po odjęciu $u$ są odległe o co najmniej $1/(2um)$ od kolejnego. Interpolujemy funkcję $F(z)=S_h(u+z)$ w tych punktach wielomianem $P$ stopnia najwyżej $m$.

Dla $|v|\le V=V(u)$ ze wzoru Lagrange’a dostajemy
$$
 |P(v)|\le M_h(u)(2um(V+1))^m
              \sum_{j=0}^m\frac1{j!(m-j)!}
 \le M_h(u)(4e u(V+1))^m
 = M_h(u)e^{(\eta+o(1))u}.
$$
Na okręgu promienia $r=u^{1/3}$ mamy $|F(z)|\le C_h e^{Du+O_h(r^2+r)}$ przez pochłonięcie $r|\Re w|$ połową gaussjanu w (1). Dla $\omega(z)=\prod_j(z-x_j)$ całka Cauchy’ego z $F(z)\omega(v)/((z-v)\omega(z))$ podzielona przez $2\pi i$ to $F(v)-P(v)$. Stąd
$$
 \sup_{|v|\le V}|F(v)-P(v)|
 \le C_h e^{Du+O_h(r^2+r)}
        \frac r{r-V}\left(\frac{V+1}{r-1}\right)^{m+1}
 \le e^{(D-\eta/3+o(1))u}.
$$
Z (4) po odcięciu ogona, wybierając ustalone $w$ z $-\Im w>D-\eta/6$, na tym samym oknie mamy $\sup|F|\ge c e^{(D-\eta/6)u}$. Zatem dolna granica w (7) jest co najmniej $D-7\eta/6$. Teraz puszczamy $\eta$ do zera. Jest istotne, że wykorzystujemy podsiatki. Bezpośrednie użycie całej siatki w oszacowaniu wielomianu kosztowałoby stałą dodatnią w wykładniku.

## 5. Co pozostaje do udowodnienia

Na dowolnym ciągu $u\to\infty$ wystarczy jeden z warunków poniżej, dla pewnych stałych $C,A$.

* Nadmiar w (5) jest co najwyżej $C(1+u)^A$ na całym oknie z §2. Wystarczy też analogiczna kontrola tylko niedoboru.
* Moduł w (5) jest co najwyżej $C(1+u)^A$ na skończonej siatce z §4.

Każdy z warunków wymusza $b_1=0$. Odwrotnie przy $b_1=0$ oba zachodzą z $A=0$, a forma dokładna z XI jest nieujemna. Dla samej granicy wystarczy nawet wzrost podwykładniczy w $u$. Po odwróceniu skali $y=1/u$ równanie (3) ma postać
$$
 \lim_{y\downarrow0}y\log(1+J_h^\pm(1/y))=b_1 .
$$
Tej wielkości nie utożsamiamy z $v I(1/v)$ z [VIII (2)](LAMBDA_VIII.md). Zerowanie obu jest równoważne. Samo (2) w obecnym rozdziale zeruje różnicę stron, a nie każdą z nich osobno.

**Kontrola liczbowa.** W [skrypcie](check_lambda_XI.py) dla $h=1/200$ porównano (1) na 24 początkowych rzędnych i (6) przy 8192 jako górnej granicy potęg liczb pierwszych, całkując po dodatniej półosi do 140 i używając symetrii. Maksymalna różnica dla $u=0,0.3,1,1.6$ wyniosła $3.16\cdot10^{-15}$ lub mniej przy 16 węzłach na odcinek oraz $4.42\cdot10^{-30}$ lub mniej przy 32. Dla $u=1$ otrzymano $S_h(1)\approx-0.018440865$ i obie części w (2) około $0.00586$. Kwadratura z modułem jest mniej dokładna w pobliżu zmian znaku. Wyniki służą kontroli stałych i orientacji konturu, bez certyfikacji przedziałowej.

## 6. Jawny przedział bez zakładania RH

Dla dokładnie tego samego czasu co w teście, $h=1/200$, uzyskujemy
$$
 \boxed{0\le u\le1.5\cdot10^{23}\quad\Longrightarrow\quad
        J_h^+(u)=J_h^-(u)<0.01.}
 \tag{8}
$$
Korzystamy z [Platta i Trudgiana, tw. 1](https://arxiv.org/pdf/2004.09765#page=2) do $T=3\cdot10^{12}$, z danych początkowych [G6 §§1–2](LAMBDA_G6.md) i z oszacowania $N(t)\le t^2$ dla $t\ge300$ wynikającego z [VII §3](LAMBDA_VII.md). Część rachunkową z ułamkami odtwarza funkcja finite_window w [skrypcie](check_lambda_XI.py). Dane o zerach pozostają zewnętrzne.

**Pierwsze 200 punktów.** Wszystkie są rzeczywiste. Ich łączny wkład do $|S_h(u+v)|$ jest mniejszy niż $0.0189$ dla wszystkich rzeczywistych $u,v$. Istotnie $400\gamma_j^2\ge q_j-1$ w G6. Przez $e^x\ge(1+x/512)^{512}$ wystarcza suma
$$
 f(q_1)+f(q_2)+f(q_3)+197 f(q_4)<0.0189,\qquad
 f(q)=\left(1+\frac{q-1}{20000\cdot512}\right)^{-512}
$$
dla $(q_1,q_2,q_3,q_4)=(79916,176770,250217,370269)$.

**Dalsze punkty.** Mamy $\gamma\ge300$ przez $q_{200}$. Dla $\gamma\le T$ wystarcza $e^{-\gamma^2/50}$. Dla $\gamma>T$ używamy $|\Im w|<1$ i $u\le T^2/60$. W obu zakresach
$$
 |e^{-hw^2}\cos((u+v)w)|\le e^{1/200+|v|-\gamma^2/300}.
$$
Suma $e^{-\gamma^2/300}$ po tych punktach jest co najwyżej $\sum_{n\ge300}(n+1)^2e^{-n^2/300}\le2\cdot301^2 e^{-300}$, bo ilorazy kolejnych wyrazów są mniejsze od $1/2$. Przy tym
$$
 \int\theta(v)e^{|v|}dv\le2 A(i)=1/\xi(1/2)<100 .
$$
Ostatni szacunek wynika choćby z $\xi(1/2)=4\int\Theta$. Na $[0,1/10]$ mamy $3<q(v)<5$, więc już pierwszy wyraz jest większy niż $9e^{-5}>9/160$. Użyliśmy też $\xi(0)=1/2$. Po scałkowaniu ogon daje mniej niż $10^{-100}$. Wzór (2) kończy dowód (8).

Po odwróceniu skali pokrywa to $y=1/u\ge 1/(1.5\cdot10^{23})$. Pozostaje całe otoczenie po prawej stronie zera poniżej tego progu. Przy zwiększaniu $u$ ponad próg nie wolno dalej stosować $u\le\gamma^2/60$ dla wszystkich niezweryfikowanych rzędnych. Nie wolno też zwiększać $h$ wraz z $u$ w twierdzeniu (3) bez nowego oszacowania stałej $c_{w,h}$. Przedział (8) nie zwiększa wysokości zweryfikowanych zer ani liczby pełnych kolumn DNR.

## 7. Odwrócenie skali z jednoczesną zmianą czasu

Można dojść do $y=0$ po części dróg. Trzeba przy tym dokładnie śledzić, co mierzy granica. Niech $h(u)\ge h_0=1/200$ i $h(u)/u\to c\ge0$. Piszmy $a_w=\Re(w^2)>0$ i
$$
 D(c)=\max\left(0,\sup_{\Re w>0}(|\Im w|-c a_w)\right).
$$
Wtedy
$$
 \boxed{\displaystyle
 \lim_{u\to\infty}\frac{\log(1+J_{h(u)}^\pm(u))}{u}=D(c).}
 \tag{9}
$$
Czas pod całką w $J$ jest wspólny dla całego okna. Z (4) dla każdego ustalonego $w$ w dolnej prawej ćwiartce mamy dolne oszacowanie przez
$$
 \frac{d|Q_w(w)|}{4 C_w}\exp(u|\Im w|-h(u)a_w).
$$
Daje ono potrzebną dolną granicę. Dla górnej odkładamy stałą część $h_0$ gaussjanu. Pozostaje
$$
 J_{h(u)}^\pm(u)
 \le \left(\int\theta(v)e^{|v|}\,dv\right)
     \left(\sum_{\Re w>0}e^{-h_0 a_w}\right)
     \exp\left(u D\left(\frac{h(u)-h_0}{u}\right)\right).
$$
Funkcja $D$ jest ciągła dla $c>0$, bo lokalnie jest maksimum z zera i skończenie wielu funkcji afinicznych. W zerze ciągłość z prawej wynika z $D(c)\le D(0)$ i dolnego oszacowania dowolnym ustalonym punktem. To dowodzi (9).

**Jawny próg.** Dla $T=3\cdot10^{12}$ mamy
$$
 0\le c_*=\sup_{\Re w>0}\frac{|\Im w|}{a_w}
 \le c_0=\frac1{4T^2-1}<2.78\cdot10^{-26}.
$$
Do $T$ licznik znika, powyżej $T$ mamy $a_w\ge4T^2-1$. Dokładnie dla $c\ge c_*$ zachodzi $D(c)=0$. Co więcej, dla wszystkich $u\ge0$ i $h\ge h_0+c_0 u$ mamy $J_h^\pm(u)<0.01$. W dowodzie §6 czynnik $e^{u|\Im w|}$ jest wtedy całkowicie pochłonięty przez $e^{-(h-h_0)a_w}$, a cały gaussjan przy $h_0$ pozostaje do sumowania.

**Gdzie kończy się przejście.** Dla dowolnej drogi $h(u)=o(u)$ z podanym dolnym ograniczeniem wraca pełny wykładnik $D(0)=b_1$. Dotyczy to także np. $h(u)=h_0+u/\log(2+u)$. Aby przejść z wyniku dla $c\ge c_0$ do zerowania przy $c=0$, wystarczyłoby wykazać $D(c_j)=0$ dla pewnego ciągu $c_j\downarrow0$. Pojedyncza bardzo mała stała $c_0$ nie pozwala zastąpić tego ciągu.
