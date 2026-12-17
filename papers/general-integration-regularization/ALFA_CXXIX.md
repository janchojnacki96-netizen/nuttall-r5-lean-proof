# Alfa CXXIX · od długiego przedziału do rzeczywistego znaku

17 grudnia 2026 · [Twierdzenie](ALFA_CXXVII.md) · [Duża masa](ALFA_CXXVIII.md) · [Lemat](ALFA_CXX.md) · [Inna droga](ALFA_CXXX.md)

**Zakończenie projektu (127.2).** Dużą masę znaleźliśmy na ruchomych prostokątach. Nie przesuwamy jednego nieruchomego prostokąta przez cały przedział czasów. Ustalimy go dopiero w wybranym punkcie.

## 1. Przejście przez zadany moduł

Niech $v=v(s,\theta)$, $w(\theta)=2i\cosh v$ oraz
$$
 M(\theta)=\frac{\cosh v}{|K_0(\theta)|}
$$
z graniczną przekątną modelu z CXXV §1. Jest to dodatnia ciągła funkcja na $I$, ograniczona z obu stron dodatnimi stałymi. Dla $a=-1$ oraz dla $3d/4\le|\theta-\theta_b|\le d$ przy każdym $a$ prawa strona (127.3) jest $\le-c_1\delta$. Stąd w tych zakresach $|I(\theta,a)|\to0$, bo $\delta R\gg\log q$. Dla $a=1$ maksimum modułu rośnie do nieskończoności przez CXXVIII. Ciągłość na prostokącie parametrów daje $a_*,\widehat\theta$ z
$$
 \frac{|I(\widehat\theta,a_*)|}{M(\widehat\theta)}
 =\max_{\theta\in I}\frac{|I(\theta,a_*)|}{M(\theta)}=1,\qquad
 |\widehat\theta-\theta_b|<3d/4 .\tag{129.1}
$$
Zapas w $C_b$ z CXXI §1 i $\delta=o(1)$ dają $p_*=q\lambda_{a_*}(\widehat\theta)\le r-c_2\eta R$.

## 2. Nowy punkt bazowy

Bierzemy (122.1)–(122.2) przy $q,\lambda_{a_*}(\widehat\theta),\widehat\theta$ z czynnikami $\epsilon_i e^{-D_i}$, $w_0=w(\widehat\theta)$. Dla $\theta=\widehat\theta+z/T$ prowadzimy nadal $C_{a_*}(\theta)$. Na stałym małym dysku w $z$ mamy zmiany $\theta,L$ rzędu $O(1/T)$, zmianę $\lambda$ rzędu $O(1/T^2)$ i analogiczne osłony po jednej pochodnej po $z$. Dlatego (122.4)–(122.5) i (124.2) działają z $\theta_0=\widehat\theta$ i mnożnikiem $B(z,w)$ równym 1 przy $z=0$. Stałe są jednostajne na $I$. Promienie dysków, $h,h_1,h_2$ oraz zakres czasów można z góry zmniejszyć jak w CXXII §4, zachowując ścisłe nierówności i dodatnią długość przedziału.

Dla rzeczywistego $z$ masa $\int B(z,w)d\nu$ różni się od $I(\widehat\theta+z/T,a_*)$ o $O(e^{-c_3 R})$ przez CXXII §3 i (127.3). Jej moduł jest więc ograniczony stałą. Dla zespolonego $z$ piszemy
$$
 b_0(w)=-\frac{\sqrt{w^2+4}}{1-\widehat\theta},\qquad
 \widetilde{\mathcal P}(x,z)=
 \mathcal P(x,\widehat\theta+z/T)-R b_0(w_0)z .
$$
Przez stacjonarność jak w CXXIV §3 mamy $\partial_z\widetilde{\mathcal P}(s,z)=o(R)$, a przez (79.2) w punkcie bazowym $\Re\widetilde{\mathcal P}(s,0)=o(R)$. Na małym dysku w $z$ przy rzeczywistym $x$ zachodzi
$$
 c_4 R\le\Re\partial_x\widetilde{\mathcal P}(x,z)\le C_4 R,
$$
gdyż przy rzeczywistym czasie działa CXXVII §1, a pochodna mieszana po $x,z$ jest $O(R)$ jak w (123.2). Zatem
$$
 \sup_{i,z}\Re(\widetilde{\mathcal P}(x_i,z)-D_i)\le o(R) .\tag{129.2}
$$
Dla $x_i\le s$ wystarcza monotoniczność, dla $x_i-s\to0$ osłona pochodnej, a przy $x_i>s$ oddzielonym od $s$ dominuje koszt. Z (122.5) wynika osłona wariacji po usunięciu obrotu przez $\exp(o(R))$.

## 3. Zastosowanie lematu i powrót do wyznacznika

Stosujemy (120.1) do mnożnika $e^{-R b_0(w_0)z} B(z,w)$ i miary podzielonej przez stałą z osłony rzeczywistej. Z (124.2) pochodna po $w$ w środku ma graniczny model $-\coth v/(1-\widehat\theta)$, więc warunek na iloraz różnicowy jest jednostajny. Po przywróceniu stałej dostajemy (124.3) z $I_*=I(\widehat\theta,a_*)$. W CXXV zmieniamy odtąd niezależnie $p,q,\theta$, bez kontynuowania krzywej $C_a$. CXXV §§2–3 daje przy tym samym $p'\le r$ i $m'\in\{2q,2q+1\}$ oba znaki z zapasem. Poza kartą mamy ubytek z CXXVII §1, a po zaokrągleniu lokalne wysokości zmieniają się o $O(1)$ przez (125.2) i stacjonarność. CXXVI §§1–2 daje $\liminf E_r\ge c-3\eta$. Granica górna jest z CXXVII §1. To kończy (127.2).

## 4. Przykład i granica tej metody

Dla $u_i=s\log i+(-1)^i s/(8i)$, $i\le D_i\le2i$ mamy $u_{i+1}-u_i\ge s/(2(i+1))$ z $\log(1+1/i)\ge1/(i+1)$. Stąd (127.1), a granica logarytmiczna kosztu to $1/s$. Jednocześnie $i(u_{i+1}-u_i)$ ma dwie różne granice częściowe, co wyklucza (109.1). Znaki są dowolne po rozpoczęciu szeregu dostatecznie późno dla dodatniości.

Przy $u_i=s\log i$ i $D_i=i/\log^2 i$ mamy nadal (85.1) z $\tau=\Gamma=1/s$, ale iloczyn w (127.1) dla sąsiadów dąży do zera. [CXXX–CXXXIII](ALFA_CXXX.md) wprowadzają osobny argument, który obejmuje również ten przykład. Weryfikacji wymagają w szczególności (128.2), przejście na oś rzeczywistą oraz wspólne zależności konturowe wymienione w CXXVI.
