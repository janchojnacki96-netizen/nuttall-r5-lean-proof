# Alfa C · druga skala po zaniku pierwszej poprawki

17 grudnia 2026 · [Punkty 2, 4, 5 i 8](STATUS.md#kolejnosc) · [Klasyfikacja](ALFA_XCIX.md) · [Pierwszy przykład](ALFA_LXXXIII.md) · [Test skalarny](check_alfa_c.py)

**Projekt twierdzenia.** W obu klasach XCIX przyjmijmy $k_c<k<1/2$, $\Gamma\ge1/\sigma_z$ i stały profil $M$ z (77.5), w tym podział (99.1) w klasie (91.5). Wówczas $C_*=0$, $M(r)\to0$. Przy przesłankach konturowych XXXVI–XXXVIII, LIII, LXXIX i przesłankach macierzowych XX.2, XXIII otrzymujemy
$$
 \boxed{E_r=\max\{M(r),\,1/\log\log r\}
                  +o(1/\log\log r).}
\tag{100.1}
$$
Jest to dokładność addytywna w normalizacji $E_r=k(m_f(r)-2r)\log r/(2r)$. W szczególności gdy $\Gamma>1/\sigma_z$, dostajemy (83.2) bez dodatkowego założenia (35.2). Przy równości sam wykładnik zaniku kosztu nie ustala stałej na nowej skali.

## 1. Które środki pozostały

Piszmy $T=\log r$, $b=1/\log T$, $q=r+O(r/T)$, $L=L(q,\theta)$ z (36.1), $\theta\le\theta_c<1$. Z XCIX §2 mamy (35.2) i (99.4) dla pewnego $1<\gamma<\Gamma$. Stosujemy oznaczenia $s=1-p/q$, $C=kLs$, $S=(1-\theta)C$. Wystarczy $c_1 b\le C\le c_2$ dla stałych $c_1,c_2>0$. Oznaczamy przez $B_k$ stałą z (77.3), tutaj równą 0.

W profilu przy dodatniej wartości koniecznie $u_n/T>\sigma_z$. Dla każdego stałego $\delta>0$ i $u_n/T\ge\sigma_z+\delta$ koszt $D_n$ przekracza $r^{1+\delta'}$ dla pewnego $\delta'>0$. **Bardzo blisko 1** nie wolno wnioskować o wielkości $D_n/v$ wyłącznie z tej nierówności. Mamy jednak $vR_k=l(\alpha-PZ^d)\le l\alpha\le P$, zatem już $kT D_n/(2r)>P$ wyklucza zwycięstwo. Jeżeli $\Gamma>1/\sigma_z$, ten sam argument działa od samego $\sigma_z$ i $M(r)=0$ od pewnego miejsca.

W przypadku równości wszystkie dodatnie wartości profilu leżą więc w dowolnym ustalonym małym otoczeniu $\sigma_z$ od pewnego miejsca. Tam $v$ jest oddzielone od 0 i nieskończoności. Zastąpienie $r,T$ przez $q,L$ dla indeksów o ograniczonym $T D_n/r$ zmienia wielkości w (77.5) o $O(\log T/T)=o(b)$. W klasie (91.5) zamiana grup (99.1) na części wyznaczone przez $1/r$ zmienia wartości po maksymalizacji na takim zwartym przedziale o $o(b)$. W (91.3) błąd kosztu to $r^{o(1)}$, a szerokość w (99.1) na tym przedziale jest $\le r^{-\delta''}$ dla pewnego $\delta''>0$. Dalsze grupy bez znaczenia dla tego porównania można pozostawić w stałym podziale. Dla $D_n$ przekraczających $r^{1+\delta'}$ utrzymujemy podział stały do oszacowania ogona.

## 2. Kontur przy $S\to0$

W odróżnieniu od XC mamy teraz $P(1-k)<1$. Macierz odniesienia i interpolację bierzemy z XXXVI dla całego szeregu. Osłony w rurze przy $K$ i przy $X_c$ mają stały zapas, jak w LXXXIII §2, przez $P(1-k)<d_0<1$. Przy $\theta\to1$ używamy osobno XXXVIII §4, gdzie wystarcza $qs\to\infty$ w tym zakresie. Przy $\theta\to\theta_\infty<1$ rozważamy resztę na lewo od $X_c$ z (37.1). Wydzielamy dokładnie tę samą miarę skoku $\mu_b$ (indeks z XXXVII). Dla pozostałej części potrzebujemy drogi, która dopuszcza $S\to0$ i lokalne siodła jednocześnie.

**Gdy $\theta_\infty>0$.** Pod parabolą z (37.2) mamy przy małym $X_m$ zapas do $P$, bo $|\Im z|\le C_{\theta_\infty}(\sqrt{X_m}+\varepsilon)$. Zachowujemy XXXVII §4. Przy małym stałym $U_->X_m$ nierówność (44.3) jest ścisła nawet dla $S=0$, gdyż $Z_U=\theta+(1-\theta)U$ jest oddzielone od 0, a $\alpha_U=\arccos(1-U)$ bliskie 0. Od $X_m$ do $U_-$ wystarczy wykres $c_*\sqrt X$ z (37.2) z pionem do $\Im z=P-\delta$ na końcu. Dalej działa LXXIX §2 z normalnym rozdzieleniem sumy. Wygaszenie na nieograniczonym pionie w środkowej części wynika z $\Im x\gtrsim\varepsilon$.

**Gdy $\theta\to0$.** Wybieramy $1/\gamma<d_*<1$ i $U_->0$ tak małe, by na części od paraboli aż do $U_-$ na wszystkich użytych wysokościach $|\theta+(1-\theta)x|^k\le1-d_*-\delta_1$ dla pewnego $\delta_1>0$. Dowolne ustalone wielokrotności $\varepsilon$ w wysokości są dopuszczalne po zwiększeniu $q$. Z (99.4) wynika $\log^+|h(x)|=O(q^{1-\delta_2})$ dla pewnego $\delta_2>0$, więc XXXVII §§3–4 działają z parabolą i wykresem $c_*\sqrt X$ do $U_-$. W $U_-$ idziemy pionowo **w górę** do wysokości odpowiadającej $\Im z=P+H$ z LXXIX, zwiększając $H$ w razie potrzeby. Współrzędną rzeczywistą końca można przesunąć o $O_H(\varepsilon^2)$ z jednostajnym zapasem. Pion ma ten sam ubytek co dolny koniec.

Do połączenia z częścią środkową wstawiamy w $U_-$ odcinek w zmiennej $z$ od $P+H$ do $P-\delta$ w części urojonej. Rozdzielamy sumę na grupy $u_n\le d_* L$ wraz z pierwszą wagą oraz pozostałe. Dla tych pierwszych na lewym końcu $\Re(z+u_n)\le-cL$. Gdy deformujemy każdą taką całkę od $P-\delta$ zgodnie z LXXIX §2, pion początkowy idzie w przeciwnym kierunku i **kasuje się dokładnie przed oszacowaniem modułów**, przy tej samej początkowej drodze w $w$. Nie potrzebujemy (44.3) przy $U_-$ na wysokości $P$. Dla kart o $X_n$ w części środkowej ich lewe końce na wysokości $P+H$ leżą w zakresie $t<-T_0$ z LXXIX, gdzie $T_0$ jest stałą długością odejścia od siodła. Pozostałe warunki na prawo od środka wynikają z $P(1-k)<1$ jak w XXXVI.

Dla ogona $u_n>d_*L$ na dodanym pionie działa (99.5), ponieważ $e^{u_n}|Y|\le e^{u_n+(1-d_*-\delta_1)L}$ i $\gamma d_*>1$. Na drodze środkowej pozostajemy na $P-\delta$. Tam przy $\Re(z+u_n)\le\delta_3 L$ stosujemy ponownie (99.5), gdyż $e^{u_n}|Y|\le e^{(1+\delta_3)L}$ przy małym $\delta_3<\gamma d_*-1$. Przy $\Re(z+u_n)>\delta_3 L$ stosujemy pierwotne wyrazy i zanik $\exp(-c q\varepsilon e^{\Re(z+u_n)})$. W obu zakresach wykładnik ujemny przekracza co do modułu $q^{1+\delta_4}$ dla pewnego $\delta_4>0$, z połową do sumowania przez XXXV. Na dodanym pionie rozdzielenie po grupach jest legalne przez (99.3). Na drogach w $w$ wystarczają ograniczone części rzeczywiste, (36.4) i $\Im x\gtrsim\varepsilon$. W szczególności nie przedłużamy szeregu po modułach pojedynczych wag ponad pierwszy pas.

**Wniosek.** Oprócz skoku mamy karty z (79.2) i zewnętrzny błąd $O(e^{-c q/L})$ w wariacji, gdy najwyższe $H_n\le o(q/L)$. Na kartach zbliżających się do progu w §1 używamy kosztu $O(q^a\log q)$, $a<1/2$, z (78.6) albo $q^{o(1)}$ z (91.4). Dla pozostałych kart ze stałym ubytkiem wystarcza (78.5). W górnej granicy z (77.2) dla $C\ge M(r)+\eta b$ mamy na kartach $H_n\le-c_\eta qb/T$ przy ustalonym $\eta>0$. Rzeczywiście na zwartym zakresie $X_n$ także $\sigma=u_n/L$ jest oddzielone od 0 i 1 przy $\theta_\infty<1$. Dla ograniczonych kosztów po normalizacji porównujemy dokładne $G_q$ z $G$ przy tym samym $C,\theta$, następnie z $G(\sigma,C,0)$ i stosujemy §1. Błąd $O(\log T/T)$ jest $o(b)$. Nie używamy tu argumentu jedynie przez przejście do granicy stałych.

## 3. Górna granica i dwa sposoby uzyskania dolnej

Ustalmy $0<\eta<1/10$ i $D=\max(M(r),b)$. Bierzemy
$$
 m_+=\left\lceil2r+\frac{2r}{kT}(D+3\eta b)\right\rceil .
$$
Dla $p\le r$ w pasie (36.1) mamy $C\ge D+2\eta b$ dla dużych $r$. Poza nim stosujemy (34.2) z XXXV. Oszacowania §2 usuwają karty. Skok może wystąpić tylko przy $\theta=O(\varepsilon^2)$. Wtedy $s\ge(1+\eta)e/\log(1/e)$, $e=\varepsilon(q,0)$. Z (38.2) i (38.3) mamy tam $d_0\le-c_\eta e$ i wykładniczo małą wariację przez (37.6). Dodatniość wynika jak w XXXVIII §4 przez ciągłość od ogona.

Jeżeli $M(r)\le(1-\eta)b$, stosujemy poziomy z (38.7) przy $p_*(r)\in\{r-1,r\}$. Na obu poziomach $C=(1+o(1))b$ przy $p=p_*$, a dla górnego poziomu przy $p\le r$ mamy $C\ge (1-o(1))b$. Wszystkie karty mają więc ubytek z §2 przy zapasie co najmniej $\eta b/2$. Kontrola znaku odniesienia przy $p=p_*$ i pośrednich czasach jest taka sama. Na krótkiej ujemnej części $|L+z|=O(L\varepsilon^{2k})=o(L)$, co przez (99.4) daje osłonę $\exp(q^{o(1)})$ potrzebną w XXXVII §5. Pierwszą potęgę daje XCIX §2. W (37.6) błąd względny $O((T_0 q^{-1/2})^k)$ wynosi $O(q^{-1/10})$ przez $k>k_c$. Stosujemy (38.6)–(38.7), w szczególności $E_r=b+o(b)$ na tych rzędach. Nie wstawiamy rozwinięcia (38.2) do testu zaokrąglenia.

Jeżeli $M(r)>(1-\eta)b$, bierzemy
$$
 q=\left\lfloor r+\frac r{kT}\left(M(r)-3\eta b\right)\right\rfloor .
$$
Stosujemy wybór z LXXX lub XCII na przedziale $[b^2,2b^2]$. Zbiory odrzucone w (80.4), (80.6) w wersji LXXXVI §2 lub (89.6) mają długości $O(q^{-\alpha_0})$ dla pewnego $\alpha_0>0$, co jest $o(b^2)$. Na karcie indeksów z §1 maksimum dokładnych progów to $M(r)+o(b)$, ponieważ zmiana czasu kosztuje $O(b^2)$, zmiana skal $O(\log T/T)$, a maksymalizator profilu leży wewnątrz karty. Poza małym otoczeniem $\sigma_z$ osłony mają stały zapas przez §1, (77.3) i odcięcia z §2. Dla zwycięskiego progu $C_*$ przy wybranym czasie $\theta_*$ kładziemy $p=\lfloor q(1-C_* /(kL_*))\rfloor\le r$.

W obu oknach czasu z XCIII §3 mamy $\theta\gg\varepsilon^2$, więc skoku w ogóle nie ma. Na tej zwartej karcie $v$ i $\beta$ są oddzielone od zera, (77.2) ma ścisły znak również w granicy $C=0$, a $s\asymp C/L\gtrsim b/L$ wystarcza do (36.1). Wobec tego argument dwóch znaków LXXXI lub XCIII daje $m_f(r)>2q$. Różnica między $M(r)$ i $D$ w tym przypadku jest co najwyżej $\eta b$. Zmniejszając $\eta$ otrzymujemy (100.1), również gdy dwa progi zgadzają się do $o(b)$. Nie potrzeba równoczesnej aproksymacji obu zmian znaku na tym samym poziomie.

## 4. Rodzina z inną stałą mimo tej samej wartości $\Gamma$

Przy $u_n=n$, $\Gamma=1/\sigma_z$, $A\in\mathbb R$ i $n\ge3$ weźmy
$$
 D_n=\exp\left(\Gamma n-\frac{A n}{\log n}\right),\qquad
 f(t)=e^{-Y}+\sum_{n\ge3} e^{-D_n}\exp(-e^nY),\qquad Y=e^{t^k}.
$$
Dla $a=R_k'(\sigma_z)>0$ mamy
$$
 \boxed{\lim_{r\to\infty} E_r\log\log r
      =\max(1,\,a A/\Gamma^2).}
\tag{100.2}
$$
Istotnie przy $n/T=\sigma_z+\lambda b+O(1/T)$ dla stałego $\lambda$ mamy
$$
 \log(D_n T/r)=(\Gamma\lambda-A/\Gamma)Tb+o(Tb).
$$
Dla $\lambda<A/\Gamma^2$ koszt w (77.5) jest $o(b)$, a dla $\lambda>A/\Gamma^2$ rośnie do nieskończoności. Dalej rośnie też $D_n$ przez różniczkowanie dla dużych $n$. Z ograniczenia $vR_k\le P$ wynika brak dodatnich kandydatów powyżej drugiego punktu. Przybliżamy próg stałymi $\lambda$ po obu stronach i stosujemy rozwinięcie $R_k(\sigma_z+\lambda b)=a\lambda b+o(b)$ oraz $M\ge0$. Otrzymujemy $M/b\to\max(0,aA/\Gamma^2)$. Wzór (100.1) daje tezę. W szczególności $A=0$ i $A=2\Gamma^2/a$ dają odpowiednio stałe 1 i 2 w (100.2).

Dla $k=2/5$ skrypt [check_alfa_c.py](check_alfa_c.py) daje $0.29263591<a<0.29263592$ i $280.01437730<2\Gamma^2/a<280.01437733$. Dla $k=9/20$ odpowiednio $0.15661546<a<0.15661547$ i $40.77766261<2\Gamma^2/a<40.77766262$. Używa metod wymiernych z LXXXII, wzoru $dv/d\sigma=1/(k(1-\sigma)(2-Z))$ i pochodnej ilorazu $N/v$. Są to osłony liczb skalarnych.

**Granice wyniku.** To projekt zależny od wcześniejszej analizy konturu i skoku. Nie rozstrzyga drugiej skali przy $k=k_c$, zerowych podciągów z dodatnim $\limsup M$ ani ogólnej klasy gęstych środków z XCVI. Szczególnej uwagi przy recenzji wymaga kasowanie pionów w §2 oraz stosowanie (38.7) tylko z zapasem względem kart.
