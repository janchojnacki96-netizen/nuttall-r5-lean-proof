# Alfa XXV · co w deficycie zależy od drugiego składnika

16 grudnia 2026 · [G06](README.md#g06) · [G07](STATUS.md) · [Audyt macierzowy](ALFA_XXIII.md) · [Kontury](ALFA_XXIV.md) · [Jeden składnik](ALFA_XXVI.md) · [Testy](check_alfa_xxiii_xxvi.py)

**Wynik do niezależnego audytu.** Dla opisanej niżej podklasy G06 pierwszy wyraz deficytu zależy tylko od wykładnika $k$. Stosunek dwóch pierwszych parametrów zaniku wpływa na kolejny wyraz. Przy tych samych parametrach zaniku zmiana różnicy stopni wielomianów może przesunąć minimum o rząd $\log^2 r$, a zmiana proporcji wag o rząd $\log r$. Przy zachowaniu wskazanych danych wiodących dwóch pierwszych składników pozostała zmiana wynosi najwyżej **dwa całkowania** od pewnego rzędu.

Rozwijamy argument dla ważonych składników theta z Alfy IX, rozdział „Dodatnie wagi i domknięcie znaków metodą macierzową”. W IX parametry zaniku były proporcjonalne do kwadratów liczb naturalnych, a stopień obu wielomianów wynosił dwa. Tu dopuszczamy ich niezależną zmianę, za to wszystkie parametry funkcji są ustalone. Wykorzystujemy dowody z [XVIII](ALFA_XVIII.md)–[XXIV](ALFA_XXIV.md). Wyniki o rzeczywistym minimum zależą od poprawności tych argumentów, w szczególności XX.2 i znaków zewnętrznych. Część o samym progu skalarnym można sprawdzać oddzielnie.

## 1. Klasa funkcji i teza

Niech

$$
f(t)=F(t^k),\qquad F(v)=e^{cv}\sum_j P_j(e^{b_0v})\exp(-a_j e^{b_0v}),
\quad k>1,\quad b_0>0,\quad c\in\mathbb R.
$$

Przez $b_0$ oznaczamy tu parametr G06, a odległość $T-t$ będziemy pisać wprost. Przyjmujemy następujące warunki.

- Składników jest przynajmniej dwa, skończenie lub przeliczalnie wiele, $0<a_1<a_2<\ldots$ i $\#\{j:a_j\le R\}\le C(1+R)^D$.
- Wielomiany rzeczywiste mają wspólne ograniczenie stopnia i współczynniki co do modułu najwyżej $C(1+a_j)^D$. Stopnie $P_1,P_2$ oznaczamy przez $n_1,n_2$, a ich współczynniki wiodące przez $c_1,c_2$. Zakładamy $c_1,c_2>0$. Dalsze składniki mogą mieć oba znaki.
- $f(t)>0$ dla $t\ge0$. Funkcja $f$ ma przedłużenie holomorficzne na otoczenie zera w zmiennej $t$.

Szereg jest normalnie zbieżny na zwartych podzbiorach $\Re\exp(b_0 v)>0$ przez zliczanie składników w przedziałach jednostkowych. Wszystkie momenty są skończone. Warunek w zerze można sprawdzić wprost. Dla $k=m_0/n_0$ w postaci nieskracalnej potrzeba i wystarcza $F^{(j)}(0)=0$ dla $n_0\nmid j$. Rzeczywiście pierwszy niezerowy wyraz o niecałkowitej potędze $t$ po odjęciu niższych potęg całkowitych wyklucza analityczność. W drugą stronę szereg z samymi potęgami całkowitymi zbiega w dysku. Dla niewymiernego $k$ pozostałaby tylko stała, wykluczona przez zanik i dodatniość.

Obejmuje to np. dodatnie sumy z nieujemnymi współczynnikami i całkowitym $k\ge2$ oraz pełną theta przy $2k$ całkowitym, przez parzystość z XVIII §6. **Przy $k=3/2,5/2,\ldots$ nie obejmuje pary theta.** Pochodna składnika w $v=0$ wynosi $x(-8x^2+30x-15)e^{-x}$ przy $x=\pi j^2$. Dla $j\ge3$ jest ściśle ujemna, a suma wszystkich pochodnych jest zerem. Para ma zatem niezerowy współczynnik przy $t^k$.

Piszemy

$$
\begin{gathered}
B_j=\log(a_j/a_1),\quad B=B_2,\quad Y=\pi/B,\quad
\nu_j=c/b_0+n_j\ (j=1,2),\quad \Delta=n_2-n_1,\\
d_0=k-1,\qquad c_*=1+\pi d_0/2,\qquad c_B=\log 2-B/2,\\
k_B=k+d_0c_B,\qquad
b_{k,B}=d_0(\pi/2-2\log 2)-\pi k d_0 c_B/2,\\
A_F=\frac{(c_2/c_1)2^\Delta e^{-\nu_2 B}}{4\sqrt\pi B^{3/2}},
\qquad a_1 k L_r\exp L_r=r.
\end{gathered}
$$

**Twierdzenie XXV.1.** Dla minimum z G00 i progu $X$ z §2 przy $e=e(X/2)$ mamy dla wszystkich dostatecznie dużych $r$

$$
X+1-2Y-C_F e<m_f(r)\le\lceil X+1+C_F e\rceil. \tag{25.1}
$$

W szczególności $C_f=\lim m_f(r)/r=2$ i

$$
\frac{2r-m_f(r)}{2r}
=\frac{c_*}{kL_r}+\frac{b_{k,B}-c_*^2}{(kL_r)^2}
+O_F(L_r^{-3}). \tag{25.2}
$$

Przy tych samych $k,a_1,a_2$ dla dwóch funkcji spełniających powyższe warunki zachodzi dokładniejszy wzór

$$
m_f(r)-m_{\tilde f}(r)
=\frac{kL_r+k_B-c_*}{B}
\left((\Delta-\tilde\Delta)L_r+\log\frac{A_F}{A_{\tilde F}}\right)+O_{F,\tilde F}(1).
\tag{25.3}
$$

Gdy dodatkowo $\Delta=\tilde\Delta$, $\nu_1=\tilde\nu_1$ oraz $c_2/c_1=\tilde c_2/\tilde c_1$, otrzymujemy

$$
|m_f(r)-m_{\tilde f}(r)|\le2 \tag{25.4}
$$

od pewnego rzędu zależnego od obu funkcji. Wszystkie stałe mogą zależeć od ustalonych danych. Nie zakładamy jednostajności przy $B\downarrow0$, zlewaniu się drugiego i trzeciego parametru ani przy $k\downarrow1$.

## 2. Próg i dwie różne skale błędu

Korzystamy z definicji $H,z_v,V[v],J_0,J_1,A,G,\varphi,S,w_*,U,V_*,g,\mathcal D$ z XVIII §1 z poniższymi podstawieniami. Dla $m=2q$, $\delta=p/q-1$,

$$
a_1\exp L=q\varepsilon,\quad
\varepsilon=\frac1{kL(1-\theta)},\quad
T=(L/b_0)^{1/k},\quad t=\theta T,\quad
C=V[B]-V[0],\qquad e(q)=\varepsilon(q,0).
$$

Amplitudy do definicji $\mathcal D$ i $\mathcal Z$ są teraz równe

$$
\mathfrak f_j(w)=\frac{c_j}{c_1}
 \frac{\exp(\nu_j z_{B_j}) H'(z_{B_j})}
 {\sqrt{w(H'(z_{B_j})-H''(z_{B_j}))}},\quad j=1,2 .
$$

Wzór na $\mathcal Z$ pozostaje taki jak w XVIII, a stosunek obu amplitud w siodle dąży do $(c_2/c_1)(2i)^\Delta\exp(-\nu_2 B)$. Stąd

$$
\mathcal Z=A_F\exp(i(\pi/4+\Delta\pi/2))(1+O(\varepsilon)).
$$

W szczególności logarytm można wybrać ciągle. Uwzględniamy zmianę potęgi w drugiej wadze **przed** obliczeniem progu,

$$
\mathcal H=qU+\Delta L-\tfrac12\log q-\tfrac32\log\varepsilon+\log|\mathcal Z|,
\quad \Theta=qV_*+\Im\log\mathcal Z,\quad Z=\exp(\mathcal H+i\Theta).
$$

Niech $\widehat q$ rozwiązuje $U=0$, a $q_0$ rozwiązuje $\mathcal H=0$, oba dla $p=r,\theta=0$ i $c_*e(q)/2\le\delta\le3c_*e(q)/2$. Piszemy $X=2q_0$, $\widehat L=L(\widehat q,0)$. Pierwsze równanie zależy tylko od $k,a_1,B$. Drugie zachowuje wpływ amplitud.

**Obliczenie.** Na razie $e=e(q)$ i $\theta=0$. Dla $h_v=\log A-v$, $A=a+ib$, średnie po $0\le v\le B$ spełniają

$$
\Re\overline{Ah_v}^{\,\mathrm{av}}=-\pi+(1+c_B)a+O(e^2),\qquad
\Im\overline{Ah_v}^{\,\mathrm{av}}=2c_B+O(e),\qquad
\Re\overline{Ah_v^2}^{\,\mathrm{av}}=-2\pi c_B+O(e).
$$

Kreska z indeksem $\mathrm{av}$ oznacza tu średnią całkową. Wystarczy użyć $b=2+O(e^2)$ i $\arg A=\pi/2-a/2+O(e^2)$. Podstawienie do rozwinięcia $H'(z_v)$ w XVIII §1 i wyłączenie czysto urojonej poprawki od przesunięcia siodła daje

$$
\begin{aligned}
-\frac{U}{Be}
 &=a+\pi d_0e-d_0(1+c_B)ae-\pi[d_0^2+d_0(2k-1)c_B]e^2+O(e^3),\\
V_*&=-2Be+2B d_0 c_B e^2+O(e^3).
\end{aligned} \tag{25.5}
$$

Równanie końca $a=2(e-\delta)(1-e)-4d_0\log2\,e^2+O(e^3)$ jest niezależne od $B$. Z pierwszej linii przy $U=0$ otrzymujemy $a=-\pi d_0e+\pi k d_0 c_B e^2+O(e^3)$ i stąd

$$
\delta=c_*e+b_{k,B}e^2+O(e^3),\qquad
\partial_\delta U=2Be(1-k_Be+O(e^2)).
$$

Reszty po podstawieniu $\delta=e h$ i wyjęciu potęg są analityczne przy ograniczonym $h$. W $V_*$ współczynnik przy $e^2$ jest niezależny od $h$, więc $\partial_\delta V_*=O(e^2)$. Dla $\theta$ na ustalonym zwartym podprzedziale $[0,1)$ druga linia (25.5) obowiązuje z $\varepsilon$ zamiast $e$ i $d=(k-1)(1-\theta)$ zamiast $d_0$.

Na końcach podanego przedziału $qU$ ma przeciwne znaki i moduł porównywalny z $qe^2$. Przy stałym $r$ mamy $q\delta'=-(1+\delta)$, $qe'=-ke^2/(1+ke)$ i $\partial_e U=O(e)$ przy stałym $\delta$. Stąd na przedziale $\partial_q(qU)=-2Be+O(e^2)$. Reszta $\mathcal H-qU$ ma rozmiar $O(\log q)$ i pochodną $O(1/q)$ z analityczności amplitudy w parametrach przy zerze. Oba pierwiastki istnieją jednoznacznie, $q_0-\widehat q=O(\log^2 r)$. Równanie na $\delta$ ma to samo rozwinięcie dla obu, bo dodatkowe wyrazy po podzieleniu przez $qe^2$ są płaskie przy $e=0$.

Na odcinku między pierwiastkami, z $e=e(\widehat q)$,

$$
\frac{d(qU)}{dm}=-Be\left(1+(c_*-k_B)e+O(e^2)\right).
$$

Rzeczywiście $U$ jest tam $O((\log q)/q)$, a $q(\partial_e U)e'=O(e^3)$. Zmiana $e$ na tym odcinku to $O(1/q)$. W punkcie $\widehat q$ część logarytmiczna ma wartość
$(\Delta-1/2)\widehat L+\log(k\widehat L)+\log(A_F/\sqrt{a_1})+O(e)$ przez $\widehat q=a_1 k\widehat L\exp\widehat L$. Twierdzenie o wartości średniej daje zatem

$$
X=2\widehat q+
\frac{k\widehat L+k_B-c_*}{B}
\left((\Delta-\tfrac12)\widehat L+\log(k\widehat L)+\log(A_F/\sqrt{a_1})\right)
+O_F(1). \tag{25.6}
$$

Błąd $O(e)$ w odwrotności pochodnej razy $O(\widehat L)$ kosztuje $O(1)$. Z $\log(\widehat q/r)=O(1/L_r)$ dostajemy $\widehat L-L_r=O(1/L_r)$. W **poprawce** w (25.6) można więc zastąpić $\widehat L$ przez $L_r$ z błędem $O(1)$. Wyraz $2\widehat q$ trzeba zachować dokładnie dla tej precyzji. Dopiero po odjęciu dwóch wzorów i zastosowaniu (25.1) otrzymujemy (25.3). Z kolei rozwinięcie $\delta/(1+\delta)$ do drugiego rzędu daje (25.2), której reszta jest znacznie większa od $\log^2 r$.

## 3. Od rzeczywistych testów do (25.1)

Przechodzimy po miejscach, w których w XVIII–XXIV występuje szczególna postać theta. Wszystkie znaki dotyczą podpisanych wrońskianów $T_{p,m}$ z XVIII. Przejścia do i od słabego $SR_r$ są z XXI §1.

**Małe rozmiary i ogon.** W XVIII §2 podstawiamy $A(v)=a_1\exp(b_0v^k)$, $\kappa_v=b_0 k v^{k-1}$. W skali $v=t+z/\kappa_t$ na małym stałym dysku mamy $\Re A(v)\ge A(t)/2$. Wyłączenie pierwszego jednomianu daje

$$
f(v)=c_1\exp(\nu_1 b_0 v^k-A(v))(1+O(1/A(t))).
$$

Niższe stopnie kosztują $O(1/A(t))$, a pozostałe składniki po podzieleniu przez pierwszy co najwyżej $C\exp(-c' A(t))$ przez stały odstęp $a_2-a_1$ i zliczanie. Dla $v\ge0$ rzeczywistego moduł jest ograniczony przez stałą razy moduł pierwszego jednomianu z wykładnikiem przez to samo oszacowanie na ogonie i zwartość na początku. Daje to krzywiznę i warunki kryterium Tody z XVIII §2. W dowodzie dla całki z $n=m-1$ mamy teraz $b\le k\log(M/a_1)$, $\psi=b_0(v^k-s^k)$ i czynnik $\exp(\nu_1\psi)$. Na ujemnej części osi $y$ zachodzi $y\le\psi\le0$, więc nawet dla $\nu_1<0$ koszt najwyżej $\exp(|\nu_1||y|)$ pochłania spadek $\exp(-cM|y|)$. Na dodatniej części pochłania go $\exp(-cM(\exp\psi-1-\psi))$ poza ustalonym otoczeniem siodła. Na dysku przy siodle amplituda jest ograniczona i oddzielona od zera. Reszta obliczenia $F_{yy}$, krzywizny po całkowaniu i majoranty Tody jest ta sama. Otrzymujemy oba zakresy XVIII §2, w tym $A(t)\ge C_0 r$ na każdym poziomie. Ponadto $A(t)=q\varepsilon \exp(-L(1-\theta^k))\ge q\varepsilon\exp(-1/\varepsilon)$, więc poza ogonem przy $q\asymp r$ mamy $\varepsilon\le E$.

**Dokładna transformata.** W XVIII §6 używamy $N_0=c_1\exp(\nu_1 L)>0$, $x=(v-t)/(T-t)$, $z=L((\theta+(1-\theta)x)^k-1)$. Na właściwej gałęzi

$$
h_j(x)=\frac{e^{c(L+z)/b_0}P_j(e^{L+z})}{N_0}
\exp(-q\varepsilon e^{B_j+z}),\qquad h_F=f(t+(T-t)x)/N_0.
$$

Definicje $\mathcal L,L_F,L_j,W_j$ z XIX §1 są liniowe w **dokładnych** $h_j$. Przedłużenie Taylora w zerze dotyczy $h_F$ i istnieje przez założenie o pełnej funkcji. Przy $\theta=O(\varepsilon)$ i $|x|=O(\varepsilon)$ mamy $T|\theta+(1-\theta)x|=o(1)$, więc działa ten sam germ. Przy $\theta/\varepsilon\to\infty$ dysk pozostaje na prawej gałęzi. W XIX §4 przy przejściu między tymi obszarami definicje są zgodne na zakładce przez tożsamość analityczną. Normalizacja Fourierowska zmienia się tylko o dodatni czynnik i dodatnią skalę.

**Oszacowanie sumy.** W pasie $\Re z\ge-L-C$, $\cos(\Im z)\ge c'\varepsilon^2$ z XIX §3 i dla dowolnego ustalonego początku sumy $j_0$ mamy zamiast (19.5)

$$
\left|\sum_{j\ge j_0} h_j\right|
\le q^{C'}(1+e^{D'\max(0,\Re z)})
\exp(-q\varepsilon e^{B_{j_0}}\Re e^z). \tag{25.7}
$$

Po wyłączeniu wykładnika koszt zliczania wynosi najwyżej
$C\sum_{j\ge j_0}(1+a_j)^D e^{-c''\varepsilon^2(a_j-a_{j_0})}$,
bo $q\varepsilon\exp(-L)=a_1$. Suma rośnie najwyżej jak ustalona potęga $1+1/\varepsilon$. Pozostałe czynniki spełniają podaną osłonę z $D'$ większym od wspólnej granicy stopni powiększonej o $|c|/b_0$. W obszarze zewnętrznym XXI wystarcza $\cos(\Im z)\ge c'a$ z $a\gtrsim\varepsilon$ i $\varepsilon\le E$, co daje tę samą osłonę. Wzrost przy dużej dodatniej $\Re z$ pochłania wykładnik podwójny.

W XIX §§3–6 bierzemy na wspólnym odcinku $j_0=3$. Dokładny odstęp w (24.3) jest dodatni dla dowolnego $B_3>B$. Przy dwóch składnikach po odjęciu zostaje tam zero, a drogę można zbudować z pomocniczym $B_3>B$. Na dwóch początkowych odcinkach przy $x_1$ występują ustalone pojedyncze składniki, z kosztem $\exp(O(q^{1-c'}))$ na dysku, jak w XXIV §4. Zatem (19.1) nadal ma resztę o wariacji $\le\exp(-c q\varepsilon^3)$ po normalizacji. Dla pełnej transformaty w XXI §3 luka drugiego składnika na drodze $z=s+i\psi$ wynosi teraz $(e^B-1)e^s\cos\psi$ w jednostkach $q\varepsilon$. W oknie $|s-\Re z_0|\le1$ jest ona co najmniej $c_B' a$ z $c_B'>0$. Poza nim wystarcza (25.7) od $j_0=1$ oraz spadek pierwszej fazy. Tym samym zachowujemy (21.4) i podział XXIV §5.

**Dwa siodła.** Na drogach XX §1 dokładna postać (20.2) brzmi teraz

$$
W_j=e^{(n_j-n_1)L} e^{-qV[B_j]}
       \big(\mathfrak f_j+O_{\log}(q^{-1/5})\big).
$$

W ustalonym otoczeniu siodła niższe jednomiany mają względny koszt $O(\exp(-L))=O(1/(q\varepsilon))$. Dalej na skończonym odcinku do $-\xi L$ wystarcza górna osłona przez potęgę $q$, a na pozostałych odcinkach działają odpowiednio (25.7) dla pojedynczej wagi na prawej drodze i osłona dysku przy $x_1$ na lewej. Obie amplitudy wiodące są analityczne i oddzielone od zera na stałym otoczeniu dróg, z ciągłą gałęzią od dodatniej półosi.

Czynnik $\exp(\Delta L)$ mnoży **całą** miarę drugiej wagi. Przy $|Z|\le q^{1-\sigma}$ mamy $qU\le C\log q$ i $qU+\Delta L\le C\log q$. Pierwsza nierówność wystarcza do (24.3), druga do zaniku poza oknami XX §2. W oknach masa górna z XVIII §3 jest przemnożona przez $\exp(\Delta L)$, więc iloczyn z wartością diagonalną jądra ma postać $Z(1+O_{\log}(q^{-1/5}))$. Jej wariacja jest $O(\varepsilon^2|Z|)$ dzięki porównaniu całki modułu i modułu całki Gaussa. Kontrola jądra z XXIII zależy od pierwszej wagi. W ilorazie mieszanym kasują się czynniki $\mathcal D$, więc $\beta= B\varepsilon(1+O(\varepsilon))$ jak w XVIII. To daje (20.1) z nowym $Z$, również dla ujemnej $\Delta$.

**Znak i poziomy całkowite.** Z (25.5) i jej wersji dla $\theta$ otrzymujemy to samo oszacowanie (2) z XVIII §4. W istocie $\Delta L$ ma pochodne po $p,\theta,q$ odpowiednio $0,O(1),O(1/q)$ na $0\le\theta\le\theta_0$. W drugim wyrazie fazy urojonej nie występuje $\delta/\varepsilon$. Dlatego $\partial_p\Theta=O(e^2)$, $\partial_q\Theta=-2Be+O(e^2)$ przy zerze, a $\partial_y\Theta=-2B+O(e)$ dla ograniczonego $y=qe(q)\theta$. Wybieramy $c_*(1-\theta_0)<1/4$. Zewnętrzna nieosobliwość z podziału XXIV §5 i ciągłość od dalekiego ogona dają (21.3). Znak mianownika od $\theta_0$ do zera ustala się jak w XXI §4. Przy ograniczonym $m-X$ każdy niedodatni test leży więc w oknie (21.5). W H3 argument XXI §5 stosuje się dla tego samego zakresu z nowym $B$.

W XXI §6 zamiast $|m-X|\le8$ ustalamy najpierw $|m-X|\le 2Y+4$. Dolny świadek ma $p=r$, a liniowe trafienie $y_0$ leży w $[Me,Y+Me)$. Po przesunięciu o $O(e)$ trafiamy w dokładną fazę na poziomie $\lfloor X-2y_0+1-C_6 e\rfloor$. Znak jest ujemny przez (21.5) z zapasem jak w XXI. Górna granica korzysta z $m-X\in[1,3]$. To kończy dowód (25.1) bez warunku arytmetycznego na $Y$. Tak samo działa (21.6).

## 4. Dlaczego przy zgodnych danych wystarczają dwa poziomy

Zaczniemy od sprawdzenia, dlaczego w (25.4) potrzeba dokładniejszej informacji niż w (25.3). Sprowadzamy najpierw $b_0$ do 1 przez dodatnią zmianę skali argumentu z G00. Wtedy $k,a_1,B$ wyznaczają to samo $L$, końce i siodło w obu modelach. Po podstawieniu $z_{B_j}$ iloraz amplitud wiodących dla każdej z wag ma względem drugiej funkcji postać stałej razy $\exp((\nu_j-\tilde\nu_j)z_{B_j})$. Trzeba więc sprawdzić, czy równość samych granic $\mathcal Z$ wystarcza na skali $e$.

**Efekt zmiany wspólnego wykładnika.** Przypuśćmy na razie tylko, że $A_F=A_{\tilde F}$ i $\Delta=\tilde\Delta$. Niech $\alpha=\nu_1-\tilde\nu_1=\nu_2-\tilde\nu_2$, więc stosunek proporcji wag wynosi $\exp(\alpha B)$. Dla $\theta=0$ i $\delta=c_*e+O(e^2)$ z formuły na $\mathcal D$ z XVIII §1 mamy dokładnie przy zgodnych logarytmach

$$
\log\frac{\mathcal Z}{\tilde{\mathcal Z}}=
\alpha\left(B+z_B(w_*)-z_0(w_*)+
T(w_*)\left\langle\frac{z_0(\xi)-z_0(w_*)}{\xi-w_*}\right\rangle\right).
$$

Tu $T(w_*)$ to pierwiastek z XVIII §1. Z równania na $z$ pierwszy fragment w nawiasie to $d_0 B e+O(e^2)$, a $T(w_*)=2iBe+O(e^2)$. Średnia ma granicę

$$
\left\langle\frac{\log\xi-\log(2i)}{\xi-2i}\right\rangle_{0,2}
=\int_0^\infty \frac{ds}{(s+2i)\sqrt{s^2+4}}
=\int_0^1\frac{du}{(1+iu)^2}=\frac{1-i}{2}.
$$

W pierwszej równości stosujemy całkę dla ilorazu różnicowego logarytmu oraz średnią $1/(s+\xi)$ z XVIII §1, w drugiej $s=1/u-u$. Na stałym obwodzie błąd wynosi $O(e)$ przez analityczność. Stąd logarytm ilorazu to $\alpha Be(k+i)+O(e^2)$. Porównując pierwiastki $\mathcal H=0$ przez pochodną po $m$ z §2 dostajemy

$$
X-\tilde X=k\alpha+O(e). \tag{25.8}
$$

To pokazuje, że same $A_F,\Delta$ nie wystarczają do (25.4). Dla przykładu $k=2$, $a_1=1$, $a_2=4$, $b_0=1$, $P_1=1$ porównajmy $c=5$, $P_2=4^5$ z $\tilde c=0$, $\tilde P_2=1$. Oba $A_F$ są jednakowe, ale progi różnią się o $10+O(e)$. Z (25.1) różnica minimów jest większa niż $10-1-2Y-o(1)>4$ dla dużych rzędów. To wniosek z granic asymptotycznych, bez wskazania konkretnego pierwszego rzędu.

**Dowód (25.4).** Przy pełnych założeniach (25.4) mamy $\alpha=0$, więc obie funkcje mają identyczne $\mathcal Z$ w całym oknie i wspólny próg $X$.

Przypominamy argument z IX z podaniem skali. Gdyby na ciągu większe minimum wynosiło $n+1$, a mniejsze najwyżej $n-2$, na poziomie $n$ mielibyśmy niedodatni test pierwszej funkcji przez kryterium ścisłe i nieujemne testy drugiej na poziomach $n,n-1,n-2$. Przez (25.1) poziom leży w ograniczonym oknie. Dla testu niedodatniego przy $p,y$ i nieparzystej wielokrotności $\pi$ oznaczonej przez $\omega$ niech

$$
u=\mathcal H/(Be),\qquad v=(\Theta-\omega)/(Be).
$$

Obie funkcje mają te same współrzędne, zatem $u^2+v^2=1+O(e)$ z (21.5). Na poziomie $n-j$, w rozmiarze $p-h$ przy $y'=y+e z$, dla ograniczonych $j,h,z$ i $y'\ge0$ dostajemy współrzędne

$$
(u+j-2h+O(e),\ v+j-2z+O(e)).
$$

Wynika to z pochodnych w §3, przy zmianie $q$ o $-j/2$. Przy każdym poziomie można wybierać osobno czas odpowiadający $y'$. Dla $j=1$ wybieramy $y'=\max(0,y+e(v+1)/2)$. Obcięcie zmienia drugą współrzędną o $O(e)$, bo $v\ge-1-O(e)$. Dla $h=0,1$ nieujemność wymusza $(u+1)^2,(u-1)^2\ge1-O(e)$. Wraz z $|u|\le1+O(e)$ daje to $u=o(1)$, $|v|=1+o(1)$. Dla $v>0$ bierzemy $j=h=0,z=v/2$, a dla $v<0$ bierzemy $j=2,h=1,z=1/2$. W obu przypadkach dla drugiej funkcji obie współrzędne dążą do zera. Z (21.5) otrzymujemy ujemny znak, sprzeczność. Rozmiar $p-1$ jest dozwolony, bo $p=r-O(1)$.

## 5. Skale i granice zastosowania

Przy tych samych $k,a_1$ i różnych $B,\tilde B$ z (25.2) mamy

$$
m_f(r)-m_{\tilde f}(r)
\sim-\frac{\pi(k-1)}{2k}(B-\tilde B)\frac{r}{L_r^2}.
$$

W szczególności oddalenie drugiego składnika zmniejsza koszt w tej skali. Dla tych samych $k,a_1,B$ przykład stanowi $k=2$, $a_1=1$, $a_2=4$, $b_0=1$, $c=0$, $P_1=1$. Porównujemy do $P_2=1$.

| Zmiana | Zmiana minimum od pewnego rzędu według dowodu |
|---|---|
| $P_2(Y)=Y$ | $(2L_r+2-c_*)(L_r-\log 2)/\log 4+O(1)$ przez wzrost $\Delta$ o 1 i iloraz $A_F$ równy $1/2$ |
| $P_2=2$ | $L_r+O(1)$ |
| Dodatkowy składnik o $a_3=9$ i $P_3=1$ | Co do modułu najwyżej 2 |

Dla pełnej theta $a_1=\pi$, $B=\log4$, $c_B=0$, $\Delta=0$, $\nu_2=9/4$, $c_2/c_1=16$. Stąd $A_F=1/(4\sqrt{2\pi}B^{3/2})$, $b_{k,B}=(k-1)(\pi/2-2\log2)$. To sprawdza poprzednie współczynniki. Przy całkowitym $k\ge2$ (25.4) stosuje się do pary i pełnej theta.

**Test brzegowy.** W XXII wystarczają $X'=2+O(e)$, $s'=-e/Y+O(e^2)$, $e'=O(e^2/r)$, lokalne H2, H3 i analityczność w zerze. Wszystkie zostały zachowane. Zatem (22.1) i (22.2) przechodzą z $Y=\pi/B$, a w rozwinięciu $1/e_N$ zamiast $\log(\pi k)$ występuje $\log(a_1 k)$.

**Dwie fazy.** Osobno w rozumowaniu H1 z XVIII §1 dla $(X-2r,s)$ mamy wektory
$v_1=(-2c_*,-1/Y)$ i $u_2=(-2b_{k,B},d_0 c_B/Y)$. Drugi współczynnik po różniczkowaniu to $u_2-(k+c_*)v_1$. Ich wyznacznik wynosi

$$
-\frac{2d_0}{Y}\left(\frac\pi2-2\log 2+(1-\pi/2)c_B\right).
$$

Znika przy jednym dodatnim $B=2(\log 2-(\pi/2-2\log 2)/(\pi/2-1))$. W tym przypadku do argumentu XVII używającego dwóch niezależnych wektorów trzeba dalszej analizy. Nie wpływa to na jednowymiarowy wynik XXII ani na (25.1)–(25.4).
