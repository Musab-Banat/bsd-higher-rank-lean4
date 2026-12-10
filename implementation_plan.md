# خطة التنفيذ التقنية (المرحلة الثانية): اصطياد $\text{Ш} \neq 0$ عند الرتبة 2، التعميم إلى الرتبة 3 (`5077a1`)، وسلسلة التبادل الصريح `BDP–Castella–Stark`

## Goal Description

بعد إغلاق المرحلة الأولى ببناء **8 وحدات رسمية في `Lean 4.36.0`** (`35/35 jobs`، صفر `sorry`) لإثبات آلية الحصر المزدوج في إيواساوا، نزول كوليفاجين-كيم المحدود الدقة، تفكيك خطوط الظل لمازور-روبين، واختزال الجسر الثاني إلى فصل واحد في فضاء سلمر الصارم $\mathrm{Sel}_{\mathrm{str}}$، تهدف **المرحلة الثانية** إلى دفع المنظومة عمودياً وأفقياً عبر ثلاثة مسارات متكاملة:

1. **المسار الأول (اصطياد وتصديق عائقة شافاريفيتش غير التافهة $\#\text{Ш}(E/\mathbb{Q}) = p^{2m} > 1$ عند الرتبة 2):**
   استخراج منحنيات فعلية من الرتبة 2 تمتلك عائقة شافاريفيتش غير تافهة (`#Ш = 4 = 2²` و `#Ш = 9 = 3²`) عبر تصفية سريعة في `pari-elldata` + التواءات الرؤية لمازور (`Mazur Visibility`)، وحساب الفائض الـ $p$-adic الدقيق $v_p(\mathcal{L}_p''/2!) - v_p(\mathrm{Reg}_p \dots) = 2m$، وتصديقها داخل نواة `Lean 4` عبر [`exact_finite_sha_order_from_padic_excess`](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/PadicValuationPinch.lean#L52-L57).
2. **المسار الثاني (تعميم المعمارية البرهانية إلى الرتبة التحليلية 3 — منحنى غاوس القياسي `5077a1`):**
   بناء وحدة رسمية تاسعة `Rank3Generalization.lean` تُعمّم كلاً من:
   - **حصر إيواساوا وشبه البساطة الآلية إلى الرتبة العامة $r$ (وخصوصاً $r = 3$):** إثبات $\mathrm{corank}(X/TX) \ge r \land \mathrm{ord}_{T=0}\,\mathrm{char}_\Lambda(X) \le r \implies \mathrm{corank} = r \land \text{isSemisimpleAtZero}$،
   - **معيار المكعّب الخارجي الموضعي $3 \times 3$ ($\bigwedge^3 E(\mathbb{Q})/pE(\mathbb{Q})$):** برهان متطابقة كرامر-بيزو الثلاثية التامة فوق `Int` لفصل ثلاث نقاط كسرية مستقلة $P_1 \wedge P_2 \wedge P_3 \neq 0$، وتصديق شهادة المنحنى الأصغر من الرتبة 3 (`5077a1`) في النواة (`by decide`)، إلى جانب فحص اختزاله **فائق التفرد عند $p = 3$** ($a_3 = -3$) و**الشاذ عند $p = 5$** ($a_5 = -4$).
3. **المسار الثالث (وحدة سلسلة التبادل الصريح `BDP–Castella–Stark` وفحص $p = 107$ على `389a1`):**
   بناء وحدة رسمية عاشرة `ExplicitReciprocityBridge.lean` تصوغ السلسلة الاستلزامية الكاملة التي تربط عدم انعدام مشتقة دالة $L$ المضادة للدويرانية (`BDP`) $\implies$ عدم انعدام فصل كاتو المعمم (`Castella 2022`) $\implies$ جبرية ستارك الإهليلجية أحادية البُعد $\implies$ إغلاق `BSD` الكامل عند الرتبة 2، مع فحص المصفوفة البلورية $D_{\mathrm{cris}}$ عند العدد الأولي فائق التفرد الوحيد $p = 107$ ($a_{107} = 0$) على `389a1`.

```mermaid
flowchart TD
    A["مكتبة المرحلة الأولى المبرهنة (8 وحدات Lean 4، صفر sorry)"] --> B["المسار 1: اصطياد #Ш = p^(2m) > 1 عند الرتبة 2"]
    A --> C["المسار 2: التعميم إلى الرتبة 3 (Rank3Generalization.lean + 5077a1)"]
    A --> D["المسار 3: سلسلة التبادل BDP-Castella-Stark (ExplicitReciprocityBridge.lean)"]
    B --> E["تصديق فائض التقييم v_p = 2 واستحالة الفائض الفردي حسابياً ورسمياً"]
    C --> F["متطابقة كرامر-بيزو 3×3 لـ P1 ∧ P2 ∧ P3 ≠ 0 + حصر إيواساوا للرتبة r"]
    D --> G["اختزال السلسلة الكاملة إلى فرضية BDP + جبرية ستارك أحادية البعد"]
    E --> H["بناء شامل (lake build + GP Suite) وتوثيق في walkthrough.md"]
    F --> H
    G --> H
```

---

## User Review Required

> [!IMPORTANT]
> **ضبط النطاق والأمانة العلمية قبل التنفيذ:**
> 1. تلتزم جميع الوحدات الجديدة بـ **صفر `sorry`** وبفصل صارم وشفاف بين المبرهنات الجبرية/الحسابية غير المشروطة وبين الفرضيتين الكونيتين المفتوحتين عالمياً (عدم الانعدام الـ $p$-adic العام وجبرية ستارك الإهليلجية أحادية البُعد).
> 2. أظهرت التجرِبة الاستكشافية السريعة أن جميع منحنيات الرتبة 2 ذات الموصل الصغير جداً ($N \le 10000$) تملك $\#\text{Ш} = 1$ (وفق حدسية ديلوناي الإحصائية >98%)؛ لذا سنستخدم في المسار الأول **تصفية سريعة مسبقة (`#c[3] >= 2` قبل `ellinit`) + التواءات الرؤية التربيعية/الأيزوجينيات** للوصول في ثوانٍ إلى منحنيات رتبة 2 ذات $\#\text{Ш} = 4$ و $\#\text{Ш} = 9$ قابلة للحساب الـ $p$-adic السريع.

---

## Proposed Changes

### المكوّن الأول: توسيع مكتبة البراهين الرسمية `Lean 4` (`/home/antigravity/bsd_rank2_lab/lean_formalization/`)

#### [NEW] [Rank3Generalization.lean](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/Rank3Generalization.lean)
إنشاء الوحدة الرسمية التاسعة لتعميم الحصر المزدوج ومعيار الاستقلال الخارجي إلى الرتبة $r$ والرتبة 3 تحديداً:
- **`general_rank_pinch_forces_semisimple`:** تعميم [`rank2_pinch_forces_semisimple_and_exact_corank`](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/IwasawaStructure.lean#L92-L101) إلى أي رتبة تحليلية $r \ge 0$ (`corankCoinvariants M ≥ r → charOrderAtZero M ≤ r → corank = r ∧ charOrder = r ∧ isSemisimpleAtZero M`).
- **`cramer3x3_elimination_identity` & `wedge3_det_invertible_implies_divisible`:** برهان متطابقة المصفوفة المرافقة (`Adjugate Matrix`) من السعة $3 \times 3$ فوق `Int` بدون أي `sorry`، بحيث إذا كان محدد اللوغاريتمات الموضعية الثلاثية قابلاً للعكس بمعامل بيزو $u \cdot \det(M_{3\times 3}) = 1 + p \cdot q$ فإن $p \mid L_1, L_2, L_3 \implies p \mid c_1, c_2, c_3$، مما يبرهن $P_1 \wedge P_2 \wedge P_3 \neq 0 \implies \mathrm{rank}_{\mathbb{Z}} E(\mathbb{Q}) \ge 3$.
- **`LocalWedge3Cert` & `cert5077a1_rank3_wedge_certified`:** شهادة مصدّقة داخل النواة (`by decide`) للمنحنى القياسي `5077a1` عند ثلاثة أعداد أولية موضعية $(\ell_1, \ell_2, \ell_3)$.

```lean
structure LocalWedge3Cert where
  label : String
  p     : Nat
  l1    : Nat
  l2    : Nat
  l3    : Nat
  m11 : Int; m12 : Int; m13 : Int
  m21 : Int; m22 : Int; m23 : Int
  m31 : Int; m32 : Int; m33 : Int
  u   : Int
  q   : Int

def LocalWedge3Cert.det (C : LocalWedge3Cert) : Int :=
  C.m11 * (C.m22 * C.m33 - C.m23 * C.m32) -
  C.m12 * (C.m21 * C.m33 - C.m23 * C.m31) +
  C.m13 * (C.m21 * C.m32 - C.m22 * C.m31)
```

#### [NEW] [ExplicitReciprocityBridge.lean](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/ExplicitReciprocityBridge.lean)
إنشاء الوحدة الرسمية العاشرة التي تربط رسمياً سلسلة التبادل الصريح:
- **`BDPStarkPackage`:** بنية رسمية تمثّل مدخلات مبرهنة `Castella (2022, Theorem B)` (عدم انعدام قيمة `BDP` الـ $p$-adic يستلزم عدم انعدام فصل كاتو المعمم في $\mathrm{Sel}_{\mathrm{str}}(\mathbb{Q}, V_p E)$) مقترنةً بفرضية جبرية ستارك الإهليلجية أحادية البُعد.
- **`bdp_castella_stark_chain_closes_bsd_rank2`:** المبرهنة الجامعة الخامسة (`Master Theorem E`) التي تُغلق `mwRank = 2`, `divShaCorank = 0`, و `isSemisimpleAtZero` مباشرةً عبر [`single_strict_motivic_class_closes_bsd_rank2`](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/StrictSelmerOneClassPinch.lean#L99-L119).

#### [MODIFY] [CensusCertificates.lean](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/CensusCertificates.lean)
إضافة شهادات الفائض الـ $p$-adic غير التافه (`v_sha = 2`, أي $\#\text{Ш}[p^\infty] = p^2 \in \{4, 9\}$) لمنحنيات الرتبة 2 المستخرجة في المسار الأول عبر [`exact_finite_sha_order_from_padic_excess`](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/PadicValuationPinch.lean#L52-L57)، وشهادة المنحنى `5077a1` من الرتبة 3.

#### [MODIFY] [BSDRank2.lean](file:///home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2.lean)
استيراد الوحدتين الجديدتين `BSDRank2.Rank3Generalization` و `BSDRank2.ExplicitReciprocityBridge` وإضافة فحوص `#print axioms` لجميع المبرهنات الجديدة.

#### [MODIFY] [Main.lean](file:///home/antigravity/bsd_rank2_lab/lean_formalization/Main.lean)
تحديث مشغّل الشهادات ليطبع نتائج الشهادات الثلاثية $3 \times 3$ على `5077a1` وشهادات اصطياد $\#\text{Ш} = p^2 > 1$ عند الرتبة 2.

---

### المكوّن الثاني: الحزمة الحسابية الموسّعة `PARI/GP` (`/home/antigravity/bsd_rank2_lab/`)

#### [NEW] [nontrivial_sha_and_rank3.gp](file:///home/antigravity/bsd_rank2_lab/nontrivial_sha_and_rank3.gp)
ملف حسابي متكامل وموثق ينفّذ ثلاثة اختبارات:
1. **اصطياد `#Ш > 1` عند الرتبة 2:** مسح سريع عبر `#c[3] >= 2` والتواءات تربيعية مختارة لرصد منحنيات رتبة 2 تحقق `#Ш_an = 4` و `#Ш_an = 9`، وحساب نسبة `ellpadicbsd / ellpadicregulator` لإثبات ظهور الفائض التربيعي $p^2$ عيانياً (`v_3 = 2` أي $3^2 = 9$).
2. **تحليل الرتبة 3 على `5077a1`:** حساب المولدات الثلاثة `[[1,0], [2,0], [0,2]]`، استخراج مصفوفة المكعّب الخارجي $3 \times 3 \pmod 5$ ومعاملات بيزو، وفحص المتجه البلوري ثنائي المركّبات $D_{\mathrm{cris}}$ عند العدد فائق التفرد $p = 3$ ($a_3 = -3$) والعدد العادي $p = 7$ والعدد الشاذ $p = 5$.
3. **اختبار العدد فائق التفرد $p = 107$ ($a_{107} = 0$) على `389a1`:** فحص منظم الفضاء البلوري $D_{\mathrm{cris}}(\text{389a1})$ عند $p = 107$ (`ellpadicregulator(E389, 107, 2, gens)`).

---

## Verification Plan

### Automated Tests
سيتم التحقق الآلي الصارم عبر الأوامر التالية بالتتابع:
1. تشغيل الحزمة الحسابية واستخراج كافة الشهادات العددية الدقيقة:
   ```bash
   gp -q /home/antigravity/bsd_rank2_lab/nontrivial_sha_and_rank3.gp | tee /home/antigravity/bsd_rank2_lab/nontrivial_sha_and_rank3_output.txt
   ```
2. بناء جميع الوحدات العشر في `Lean 4.36.0` وتشغيل المصدّق التنفيذي:
   ```bash
   ~/.elan/bin/lake -d /home/antigravity/bsd_rank2_lab/lean_formalization build && ~/.elan/bin/lake -d /home/antigravity/bsd_rank2_lab/lean_formalization exe bsdrank2
   ```
3. التدقيق الآلي لخلو كامل المستودع من أي `sorry`:
   ```bash
   rg -n "\bsorry\b" /home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2/ /home/antigravity/bsd_rank2_lab/lean_formalization/BSDRank2.lean /home/antigravity/bsd_rank2_lab/lean_formalization/Main.lean
   ```

### Manual Verification
- مراجعة مخرجات `#print axioms` أثناء البناء للتأكد من عدم تسرب أي مسلّمة خارجية غير قياسية.
- توثيق كافة النتائج والجداول ومخرجات التحقق في وثيقة الإنجاز النهائية `walkthrough.md` وتحديث الملخص المرجعي.
