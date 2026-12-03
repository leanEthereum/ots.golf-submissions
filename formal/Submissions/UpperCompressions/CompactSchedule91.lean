import Submissions.UpperCompressions.ProofBundle00

/-!
# Exact finite certificate for the chain-18 compact schedule

This file contains the 160 class populations, alias multiplicities, and upward-rounded
winner-kernel numerators emitted by the independent exact checker.  All finite arithmetic is
replayed by `decide +kernel`; no native evaluator or additional axiom is used.

The per-tier kernel witnesses are scaled by `2^80`.  A `2^512` fixed-point interval calculation,
replayed by the kernel with twenty outward-rounded squarings, proves that every true winner kernel
lies below its emitted witness.  The file also supplies the concrete class/alias decoder and exact
fibers, the resulting unconditional moment bounds, the telescoping winner-mass identity, and the
collision-aware availability theorem.
-/

namespace OptimalOTS.Chain18Compact

open scoped BigOperators
open WeightedReplacement
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev Tier := Fin 160

def classCounts : List ℕ := [
  163246019764821822392901173942427,
  123224575912474424660709498992505,
  93014787372847850430637425386253,
  70211232626459671355930418060393,
  52998201494696395869555715154996,
  40005122155273385343692637445436,
  30197431461078976471953725843772,
  22794199345935514366840566463151,
  17205948330433492170671820707466,
  12987717128851889654129888544251,
  9803631135570303082422293757715,
  7400158779864719851077585707679,
  5585924332280739239625881120849,
  4216469790235614480160635712982,
  3182752531547261743103234484336,
  2402462878345242135443259583947,
  1813470244319381163413890161451,
  1368876023221812483767021024339,
  1033279310815712126890631824841,
  779958122548278652697752841459,
  588741664308492931438471631930,
  444404237837323396559924092768,
  335452896886710744105887466197,
  253212322184944906126451081905,
  191134049005354844885316312042,
  144275044997957856859199706621,
  108904120311948922540424740241,
  82204830583511676090376563036,
  62051216540981689774369578234,
  46838523550850142805316439433,
  35355422177249786115537723935,
  26687555327717121786166248716,
  20144731926528563689937214712,
  15205969905450651176589330481,
  11478012550486470934482716412,
  8664015057947207293556861189,
  6539907956045563485418039535,
  4936555319247617834938266501,
  3726287113961371988426675263,
  2812733305454987146360639656,
  2123150259755192737914049777,
  1602628424323565217215632053,
  1209720069092527493418929336,
  913138942596927773708996969,
  689269049908720442044429541,
  520284186028098461067238569,
  392728490309869053658791240,
  296444996737633478326811805,
  223766864385115545707165708,
  168906888606254778911741574,
  127496681836450327818157199,
  96238830522457029599327918,
  72644330577570047023390183,
  54834394185561597162904109,
  41390846444802441766063371,
  31243199389177954949234670,
  23583411421437053073450934,
  17801544695438152350665516,
  13437197022371187449255144,
  10142840953629012727300818,
  7656150826458704842821316,
  5779114244338484221036517,
  4362264689776795587884155,
  3292779749264634861330852,
  2485497238768788217041740,
  1876133863246719422082825,
  1416166426106715841323713,
  1068967989500240285101461,
  806891315240720567854794,
  609067346046471588715176,
  459743423978406596354963,
  347028921139200388207369,
  261948399161165810484089,
  197726901966901113581128,
  149250470656042206040897,
  112658922020049271011874,
  85038464132653700769844,
  64189672342258354039151,
  48452349836407891723634,
  36573326592566549358763,
  27606669660710596173460,
  20838358600805202433709,
  15729428032852582336126,
  11873049775586701544320,
  8962137047107370863159,
  6764891064214781882556,
  5106342824813867567421,
  3854420250474095901945,
  2909431218247004230808,
  2196125016578124088764,
  1657700079129507102262,
  1251280831903657354200,
  944503474274053224166,
  712938818820089412728,
  538146969842550120927,
  406208933793387463541,
  306618233015791363430,
  231444261340860185882,
  174700758980054896719,
  131869117886836717238,
  99538557988394563471,
  75134521184111956844,
  56713654847374262888,
  42809059139870106520,
  32313474997297480575,
  24391110896292471247,
  18411087047613108060,
  13897197080062458333,
  10489986660790138245,
  7918129310933676722,
  5976820023860230505,
  4511466131030400200,
  3405376688443738742,
  2570470065284787000,
  1940259760969491891,
  1464559896194987496,
  1105488764460890144,
  834452197631026205,
  629866523702176783,
  475439790251380899,
  358874382968087597,
  270887725339351577,
  204473075119003450,
  154341552713345093,
  116500968577925411,
  87937910387581246,
  66377773600086613,
  50103625886063536,
  37819481009607591,
  28547094201558893,
  21548060487021261,
  16265012383063100,
  12277234327473315,
  9267159251848368,
  6995079294689484,
  5280056770981704,
  3985515263440206,
  3008363395925456,
  2270785170317584,
  1714043096863091,
  1293800634679672,
  976591447888187,
  737154308483820,
  556421412141519,
  419999907221358,
  317025713961524,
  239298357972804,
  180627920593414,
  136342100510126,
  102914131466342,
  77681925228027,
  58636073691321,
  44259827611425,
  33408308593529,
  25217335333041,
  19034603429859,
  14367738235373,
  10845083881597,
  8186105893906,
  6179050372106
]

def aliasCounts : List ℕ := [
  380503715867628776232284688357637218433,
  504085460722018991217943721281146622771,
  667804753153125076407557410009289405477,
  884697715700069667772028216293777911011,
  1172034434552106089015610925051653008349,
  1552694099521131440396315121094935988579,
  2056986773897478820695613715623567702163,
  2725066854879071204050330053315215825597,
  3610130399569211703171214728099386443409,
  4782650908151252988926649073532974993893,
  6335990844835232468984956003093371324860,
  8393835722839800125684445373471870717465,
  11120042704866565269710358983452173544881,
  14731687931207512598616918754970805016946,
  19516351493063826126858645291751418283339,
  25855016400461040968849107095120773094777,
  34252404921277275257807654295446502628850,
  45377167886189099954572069598129612570355,
  60115127120931547429123521052936879983319,
  79639810555688098923772546908148914076750,
  105505896536256096834347821948873492354394,
  139773008068957416855626652279390742309367,
  185169714429661977993812110978792947791061,
  245310799194622492968800523584916765665708,
  324985095247863604416295004727857526434192,
  430536806431037965526387536947051807701923,
  570370679669314210659986893649732048607197,
  755621253400819027610539920190289971453569,
  1001039473256592559180734105336052302257715,
  1326167274544409556219087134374036878620058,
  1756893661450457255667187616980576689357847,
  2327516190911762695781194434223276461470330,
  3083472013807986711526732432289631267163167,
  4084955942129637135124693303202808614997967,
  5411713643620509257375560848962667729332476,
  7169391639519189496209418176158342411470322,
  9497949747701665419598472044258502382860443,
  12582805844173575024477503557115617361654086,
  16669600388114104833744588616709819449552423,
  22083756394766779633924211684138548503512563,
  29256392398848516453370150766936891827066134,
  38758651836175172247260558405863714280797067,
  51347182466528169996955348287789416329778487,
  68024387334156019377844646604429855454032904,
  90118245015268025824804202578891429610297247,
  119388055199818149894695018236161045909840757,
  158164530085670079160487693575380728718374172,
  209535387018490127348647307822194677606724130,
  277591221076460987979583296642068962515787910,
  367751236398151682066581820066415415993730677,
  487194774220050837866580994583328570210580833,
  645433000213157890532999500705376496541272073,
  855066274645996537259129759098917750447172058,
  1132787514911046770642197855884501813138691334,
  1500711448458795875449239146629227199441212688,
  1988135605044045750696391641996786277546631259,
  2633873276902280255400815035542284159237231589,
  3489344221742337383934268864421852550766820733,
  4622669223179542160411922441238359754619271225,
  6124094561385255378617761955892385112613351649,
  8113178348897057097709881783018638750061511460,
  10748310985886255204370529069742173860239134555,
  14239327858001517759891549809396725409601342991,
  18864218639278002982881134949399401418121160482,
  24991263781039085975869408749499608112642444331,
  33108360942657639354719506408662248264763020243,
  43861876666488855891300100843928796275512663487,
  58108117110368449973213374886897230324915244265,
  76981516528758324426613624734410983548812367175,
  101984973458707914945766257097108675809206395529,
  135109528231191293051098515077617808398786344004,
  178992911937155783217541413399004627371710591379,
  237129592393110565028173632304511441152719861416,
  314149043469628920779385563871746436938557933795,
  416184396927396906735791324119975490502352143426,
  551360833277462847684626996524037625989588569072,
  730442603293248094886854993830950973159994561643,
  967690203961706139566641518676329620622856024814,
  1281995967808362179801041836380413042187170867558,
  1698388495339659945963595818268657168780141046835,
  2250025732351093536840531077806500262586779260670,
  2980835406043684177864204383799614374450276739295,
  3949013084988201514123652257442391611991355398010,
  5231656423174192679916130182214888932871195885686,
  6930904626275895965409783751883201366478361545085,
  9182072043953157642088488298212280790665777135122,
  12164423590846403431755175589645028097018513541018,
  16115450076694362854583064568232425148415421788634,
  21349780235925683272783985985211006481007204216408,
  28284235483961754671511386674354602634469819132406,
  37471022595193053937120204055094649656290769154514,
  49641707550665722604447101470163437837939002416737,
  65765472349222756115355891367471300185245929798767,
  87126293983986326889018373671576844586031320751078,
  115425191633595477740217067569645648417701502803893,
  152915684401735417039151825292859155593602088000774,
  202583246632681522284119369791877498642338988713803,
  268383051544466584331886007044214139884567661134908,
  355554935672641548174229452803464766233884539143375,
  471040666052074316382130521581877222609621886046689,
  624036738892252114521198714225245657818324820827492,
  826726731496761625402521044336317528774956551194863,
  1095251527842433111512709723904697097013133468831265,
  1450994681246422479434136690393452022911496036257023,
  1922285273444285623220264032651834062227302899628698,
  2546653876702141785543884770212739330414938572721624,
  3373821271958410564787964595105016874770656683277567,
  4469657929096297071695641222706351505373028809777507,
  5921429562278997800430239750000065223254124754449014,
  7844746490227578374695185718002594772185414293915474,
  10392770214452029872840254136711315771153925299399847,
  13768410383018458186799799124530516799908661030511657,
  18240483448397020596521240684679522347855184128087076,
  24165119819916347521735595819444298389612989849796507,
  32014124278945845993841867359723371643037420895864661,
  42412548153541108245308936501614738873873358375657074,
  56188465335879582225333457791706195272033167769866174,
  74438916090650747441097606244691744240069210323970178,
  98617270141642877233232560432487136797272006063329229,
  130648966272411527634094979820412359666863102109661650,
  173084845475411454567145461841048057224950013481634173,
  229304288495539257724168188818401879167103405790769928,
  303784334856624473334786181893242757827340156549049287,
  402456214992738364938107266791325006235692333734650740,
  533177688386058211897176545175936945534191219695285312,
  706358803016169580228109113673337637551223837463657657,
  935790909399136918760363714798482449999349477866363469,
  1239744949045548716235084431375448593769026815291748088,
  1642426481350585223697999777431090069491197847947740796,
  2175903322507797435606551327830354987687837425208476142,
  2882659307482840827584150361943336717310501369374903056,
  3818977548753465133072715417839613994543756942584417333,
  5059422624370373269609985471802730934262607982670214021,
  6702778643706362608455504929261633691788615093229302183,
  8879916081619262059975388676177765453369602691123173973,
  11764213874080391425388516452754658718626792580266647818,
  15585366763217010448955868283874682057211492470417026915,
  20647677473155319084487256162030249318790196998778193963,
  27354290459994412023338137888435042883822966877275073046,
  36239297153493078138688356793039792109870307215212169713,
  48010269477487238741459834707893442179652409349804636616,
  63604608923655960813301681407833636871366585209981882812,
  84264198697929022308421187694168491574314154528482800039,
  111634304082670166919164863857287966308242007490461884560,
  147894597244226108436079724773128326801581507458259984016,
  195932741054101946543397515242870778199855033877633980442,
  259574355826438467530013822006415459713879255251355043659,
  343887683128097297976614428040795436667041271887523532800,
  455587209590494742323552899932951615391453593544127772245,
  603568394700294187642591188054359310991159716864286346786,
  799616087510460335530627798299936106232182715010313545150,
  1059343049606493560540830692973685559993055908255896936432,
  1403433327089616777560921431986321196416414895399997871129,
  1859289492229682540442382003131277439598438008357447085739,
  2463214939277425925262110178782761660582700533082116359967,
  3263305030231207716638801707283023763673278014818689143374,
  4323277338682840475593067711752963657440695661818486597352,
  5727546029083196272933477607424320385524149684479103535560,
  7587944491086538205619129186385947234557024628391869091491,
  10052631614968406853396363869945356467790349415284433546834
]

/-- Upward-rounded true winner multipliers, with common denominator `2^80`. -/
def kernelNumerators : List ℕ := [
  969538078991402286335657307071,
  552426282755565082524494858320,
  314762991166390654864553196105,
  179346482607253888963580921275,
  102188478380472395688327934982,
  58225184073267411252322389329,
  33175668050944403387447855281,
  18902896333099076690372369082,
  10770525597550197077356326387,
  6136847211079531366653144950,
  3496661512645178004897636776,
  1992332157550178211103911364,
  1135193158927080845858694667,
  646811383500611686150750785,
  368540663140274097091398953,
  209987305214151492449271353,
  119646648132859232718872084,
  68172292963762693966067638,
  38843212058787655211264793,
  22132080382872957172635902,
  12610410115531331459333631,
  7185153521273606557870522,
  4093952145310969691937122,
  2332648712503802719752948,
  1329094278800802129740493,
  757289796540054702968232,
  431487571677370888397454,
  245852339726668026218273,
  140081334150353477382256,
  79815283750564347218839,
  45476991181453003816810,
  25911780371518455187204,
  14763952978686311440383,
  8412167695771788128354,
  4793062135195060484608,
  2730977142899395095362,
  1556047823724003770461,
  886599913648033948770,
  505163888728013136107,
  287830478595844264186,
  163998973912236546616,
  93442693975304399094,
  53241396663813868743,
  30335656462070951337,
  17284516052392077087,
  9848292071279647085,
  5611312874459638605,
  3197186115685293999,
  1821676353181178649,
  1037945122448206658,
  591394706437869016,
  336961546132939631,
  191991994640757502,
  109392051721685339,
  62328730899212205,
  35513270498565557,
  20234520785583449,
  11529090453236316,
  6568966370717764,
  3742819638114609,
  2132556908577501,
  1215072601850907,
  692314927821899,
  394461873238974,
  224753383512143,
  128058176426008,
  72963936491679,
  41572780203501,
  23686983123475,
  13496162571521,
  7689723433372,
  4381380879500,
  2496382709290,
  1422365441860,
  810421748294,
  461754196623,
  263093721515,
  149902883220,
  85410124906,
  48664088898,
  27727307930,
  15798166378,
  9001306085,
  5128663976,
  2922152185,
  1664950337,
  948636009,
  540502613,
  307961097,
  175466328,
  99975040,
  56962528,
  32455387,
  18492014,
  10536139,
  6003142,
  3420390,
  1948824,
  1110374,
  632654,
  360465,
  205381,
  117019,
  66674,
  37989,
  21645,
  12333,
  7027,
  4004,
  2281,
  1300,
  741,
  422,
  241,
  137,
  79,
  45,
  26,
  15,
  9,
  5,
  3,
  2,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1,
  1
]

def classes (i : Tier) : ℕ := classCounts.getD i.val 0
def aliases (i : Tier) : ℕ := aliasCounts.getD i.val 0
def kernelNumerator (i : Tier) : ℕ := kernelNumerators.getD i.val 0

def familyCardinality : ℕ := ∑ i : Tier, classes i
def acceptedAliases : ℕ := ∑ i : Tier, classes i * aliases i

def R : ℕ := 2^256
def L : ℕ := 2^20
def KQ : ℕ := 2^80
def kappa : ℝ := ((2:ℝ)^127)⁻¹

theorem familyCardinality_exact :
    familyCardinality = 665873648918166247184238334009407 := by
  decide +kernel

theorem acceptedAliases_exact :
    acceptedAliases =
      9938514739378411853906048441678916651529820103319088037645378738422598714 := by
  decide +kernel

theorem acceptedAliases_bounds : 90 * 2^236 ≤ acceptedAliases ∧ acceptedAliases < R := by
  rw [acceptedAliases_exact]
  norm_num [R]

/-- Every alias multiplicity is nonzero and fits in a 256-bit oracle-answer fiber. -/
theorem aliases_valid (i : Tier) : 0 < aliases i ∧ aliases i < R := by
  revert i
  decide +kernel

/-! ## Concrete class and alias fibers -/

/-! ## Exact integer moment numerators -/

def wMax : ℕ := (kernelNumerators.foldl max 0)
def gMax : ℕ := (List.zipWith (fun a k => a*k) aliasCounts kernelNumerators).foldl max 0
def diagonalMax : ℕ :=
  (List.zipWith (fun a k => a*k^2) aliasCounts kernelNumerators).foldl max 0

def cNumerator : ℕ :=
  ∑ i : Tier, classes i * aliases i^2 * kernelNumerator i^2

def aNumerator : ℕ :=
  ∑ i : Tier, classes i * aliases i^3 * kernelNumerator i^2

def hNumerator : ℕ :=
  ∑ i : Tier, classes i * aliases i^2 * kernelNumerator i

def remainingAliases : ℕ := R - acceptedAliases

def positiveFactor (i : Tier) : ℕ := aliases i * 2^128 - remainingAliases

def positiveNumerator : ℕ :=
  ∑ i : Tier, classes i * aliases i * kernelNumerator i * positiveFactor i

def positiveDenominator : ℕ := 2 * R * KQ * remainingAliases

theorem wMax_exact : wMax = 969538078991402286335657307071 := by
  decide +kernel

theorem gMax_exact :
    gMax = 368912841731391159996121873053799279753792043751108512333583782439743 := by
  decide +kernel

theorem diagonalMax_exact :
    diagonalMax =
      357675047887512212279916173234156306261247428955963392108320318746215232138237589900780473705322753 := by
  decide +kernel

theorem cNumerator_exact :
    cNumerator =
      38984091411247665538439640243082086940165343678461858459295019386018080147521453926228902195863035699709976774119421298671629628815248436577665716486387992409548313505914 := by
  decide +kernel

theorem aNumerator_exact :
    aNumerator =
      19649939543441766812600700444728531743039144056138725388855996775025516168290679298813812923619311416175534444783860447106876053144964773967712021873364440740411100392489057317667389437128967682108523807309476 := by
  decide +kernel

theorem hNumerator_exact :
    hNumerator =
      93470486694457200176020535586356677359989345857845006148865413699343330483881297024308807364441767096653000905091856517899900482835995328198 := by
  decide +kernel

theorem positiveNumerator_exact :
    positiveNumerator =
      15598704492208889026014096050214700707095032016066172286544662601688636635362247932248927621743781455174837006462549718399836019877413527326337136620397413033127673021653162103064 := by
  decide +kernel

theorem positiveDenominator_exact :
    positiveDenominator =
      32415307914866185062370005781725725461396840899232420566604808266633599904326334640163440267231634121090479075620098546648876180995033765875517624842626914813644050390258269814784 := by
  decide +kernel

/-! These are the exact integer comparisons checked by the independent certificate. -/

/-! Real-number forms used by the security proof. -/

def wRatio : ℝ := (wMax:ℝ) / (L*KQ:ℕ)
def gRatio : ℝ := (gMax:ℝ) * 2^127 / (L*R*KQ:ℕ)
def diagonalRatio : ℝ := (diagonalMax:ℝ) * 2^127 / (L^2*R*KQ^2:ℕ)
def cRatio : ℝ := (cNumerator:ℝ) * 2^127 / (L*R^2*KQ^2:ℕ)
def aRatio : ℝ := (aNumerator:ℝ) * 2^254 / (L*R^3*KQ^2:ℕ)
def hRatio : ℝ := (hNumerator:ℝ) * 2^127 / (R^2*KQ:ℕ)
def positiveRatio : ℝ := (positiveNumerator:ℝ) / positiveDenominator

theorem wRatio_lt : wRatio < 4/5 := by
  unfold wRatio
  rw [wMax_exact]
  norm_num [L,KQ]

theorem gRatio_lt : gRatio < 43/100 := by
  unfold gRatio
  rw [gMax_exact]
  norm_num [L,R,KQ]

theorem diagonalRatio_lt : diagonalRatio < 33/100 := by
  unfold diagonalRatio
  rw [diagonalMax_exact]
  norm_num [L,R,KQ]

theorem cRatio_lt : cRatio < 33/100 := by
  unfold cRatio
  rw [cNumerator_exact]
  norm_num [L,R,KQ]

theorem aRatio_lt : aRatio < 1/4 := by
  unfold aRatio
  rw [aNumerator_exact]
  norm_num [L,R,KQ]

/-- The finite schedule certificate's `H / κ` bound. -/
theorem hRatio_lt : hRatio < 2453/2500 := by
  unfold hRatio
  rw [hNumerator_exact]
  norm_num [R,KQ]

theorem positiveRatio_lt : positiveRatio < 241/500 := by
  unfold positiveRatio
  rw [positiveNumerator_exact, positiveDenominator_exact]
  norm_num

def probability (i : Tier) : ℝ := (aliases i : ℝ)/(R:ℝ)
def kernelUpper (i : Tier) : ℝ := (kernelNumerator i : ℝ)/(KQ:ℝ)
def winner (w : Tier → ℝ) (i : Tier) : ℝ := probability i * w i

structure KernelBounds (w : Tier → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  upper : ∀ i, w i ≤ kernelUpper i

def hValue (w : Tier → ℝ) : ℝ :=
  ∑ i : Tier, (classes i : ℝ) * probability i ^ 2 * w i

def cValue (w : Tier → ℝ) : ℝ :=
  ∑ i : Tier, (classes i : ℝ) * winner w i ^ 2

def aValue (w : Tier → ℝ) : ℝ :=
  ∑ i : Tier, (classes i : ℝ) * probability i * winner w i ^ 2

theorem h_kernelUpper_eq :
    hValue kernelUpper = (hNumerator:ℝ)/((R:ℝ)^2*(KQ:ℝ)) := by
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  have hK : (KQ:ℝ) ≠ 0 := by norm_num [KQ]
  unfold hValue probability kernelUpper
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hR) hK)).2
  rw [Finset.sum_mul]
  unfold hNumerator
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hR,hK]

theorem c_kernelUpper_eq :
    cValue kernelUpper = (cNumerator:ℝ)/((R:ℝ)^2*(KQ:ℝ)^2) := by
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  have hK : (KQ:ℝ) ≠ 0 := by norm_num [KQ]
  unfold cValue winner probability kernelUpper
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hR) (pow_ne_zero 2 hK))).2
  rw [Finset.sum_mul]
  unfold cNumerator
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hR,hK]

theorem a_kernelUpper_eq :
    aValue kernelUpper = (aNumerator:ℝ)/((R:ℝ)^3*(KQ:ℝ)^2) := by
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  have hK : (KQ:ℝ) ≠ 0 := by norm_num [KQ]
  unfold aValue winner probability kernelUpper
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 3 hR) (pow_ne_zero 2 hK))).2
  rw [Finset.sum_mul]
  unfold aNumerator
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hR,hK]

theorem h_le_kernelUpper {w : Tier → ℝ} (hw : KernelBounds w) :
    hValue w ≤ hValue kernelUpper := by
  unfold hValue
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hw.upper i)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem winner_nonneg {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    0 ≤ winner w i := mul_nonneg (by unfold probability; positivity) (hw.nonneg i)

theorem winner_le_kernelUpper {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    winner w i ≤ winner kernelUpper i := by
  unfold winner
  exact mul_le_mul_of_nonneg_left (hw.upper i) (by unfold probability; positivity)

theorem c_le_kernelUpper {w : Tier → ℝ} (hw : KernelBounds w) :
    cValue w ≤ cValue kernelUpper := by
  unfold cValue
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (winner_nonneg hw i) (winner_le_kernelUpper hw i) 2
  · positivity

theorem a_le_kernelUpper {w : Tier → ℝ} (hw : KernelBounds w) :
    aValue w ≤ aValue kernelUpper := by
  unfold aValue
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (winner_nonneg hw i) (winner_le_kernelUpper hw i) 2
  · exact mul_nonneg (Nat.cast_nonneg _) (by unfold probability; positivity)

theorem h_value_lt {w : Tier → ℝ} (hw : KernelBounds w) :
    hValue w < (2453/2500)*kappa := by
  apply (h_le_kernelUpper hw).trans_lt
  rw [h_kernelUpper_eq]
  rw [show (hNumerator:ℝ)/((R:ℝ)^2*(KQ:ℝ)) = hRatio*kappa by
    unfold hRatio kappa
    push_cast
    field_simp]
  exact mul_lt_mul_of_pos_right hRatio_lt (by unfold kappa; positivity)

theorem c_value_lt {w : Tier → ℝ} (hw : KernelBounds w) :
    cValue w < (33/100)*(L:ℝ)*kappa := by
  apply (c_le_kernelUpper hw).trans_lt
  rw [c_kernelUpper_eq]
  have hL : (L:ℝ) ≠ 0 := by norm_num [L]
  rw [show (cNumerator:ℝ)/((R:ℝ)^2*(KQ:ℝ)^2) = cRatio*(L:ℝ)*kappa by
    unfold cRatio kappa
    push_cast
    field_simp [hL]]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right cRatio_lt (by norm_num [L] : (0:ℝ)<L))
    (by unfold kappa; positivity)

theorem a_value_lt {w : Tier → ℝ} (hw : KernelBounds w) :
    aValue w < (1/4)*(L:ℝ)*kappa^2 := by
  apply (a_le_kernelUpper hw).trans_lt
  rw [a_kernelUpper_eq]
  have hL : (L:ℝ) ≠ 0 := by norm_num [L]
  rw [show (aNumerator:ℝ)/((R:ℝ)^3*(KQ:ℝ)^2) = aRatio*(L:ℝ)*kappa^2 by
    unfold aRatio kappa
    push_cast
    field_simp [hL]]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right aRatio_lt (by norm_num [L] : (0:ℝ)<L))
    (sq_pos_of_pos (by unfold kappa; positivity))

theorem kernelNumerator_le_wMax (i : Tier) : kernelNumerator i ≤ wMax := by
  revert i
  decide +kernel

theorem winnerNumerator_le_gMax (i : Tier) :
    aliases i * kernelNumerator i ≤ gMax := by
  revert i
  decide +kernel

theorem diagonalNumerator_le (i : Tier) :
    aliases i * kernelNumerator i ^ 2 ≤ diagonalMax := by
  revert i
  decide +kernel

theorem w_value_lt {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    w i < (4/5)*(L:ℝ) := by
  have hnat := kernelNumerator_le_wMax i
  have hcast : (kernelNumerator i : ℝ) ≤ (wMax:ℝ) := by exact_mod_cast hnat
  have hL : (0:ℝ) < L := by norm_num [L]
  calc
    w i ≤ kernelUpper i := hw.upper i
    _ ≤ (wMax:ℝ)/(KQ:ℝ) := by
      unfold kernelUpper
      exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = wRatio*(L:ℝ) := by
      unfold wRatio
      push_cast
      field_simp [ne_of_gt hL]
    _ < (4/5)*(L:ℝ) := mul_lt_mul_of_pos_right wRatio_lt hL

theorem winner_value_lt {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    winner w i < (43/100)*(L:ℝ)*kappa := by
  have hnat := winnerNumerator_le_gMax i
  have hcast : ((aliases i * kernelNumerator i : ℕ) : ℝ) ≤ (gMax:ℝ) := by
    exact_mod_cast hnat
  have hL : (0:ℝ) < L := by norm_num [L]
  calc
    winner w i ≤ winner kernelUpper i := winner_le_kernelUpper hw i
    _ ≤ (gMax:ℝ)/((R:ℝ)*(KQ:ℝ)) := by
      unfold winner probability kernelUpper
      rw [div_mul_div_comm]
      push_cast at hcast
      exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = gRatio*(L:ℝ)*kappa := by
      unfold gRatio kappa
      push_cast
      field_simp [ne_of_gt hL]
    _ < (43/100)*(L:ℝ)*kappa := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right gRatio_lt hL)
        (by unfold kappa; positivity)

def diagonalValue (w : Tier → ℝ) (i : Tier) : ℝ := probability i * w i ^ 2

theorem diagonal_value_lt {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    diagonalValue w i < (33/100)*(L:ℝ)^2*kappa := by
  have hnat := diagonalNumerator_le i
  have hcast : ((aliases i * kernelNumerator i^2 : ℕ) : ℝ) ≤ (diagonalMax:ℝ) := by
    exact_mod_cast hnat
  have hL : (0:ℝ) < L := by norm_num [L]
  have hsq : w i ^ 2 ≤ kernelUpper i ^ 2 :=
    pow_le_pow_left₀ (hw.nonneg i) (hw.upper i) 2
  calc
    diagonalValue w i ≤ diagonalValue kernelUpper i := by
      unfold diagonalValue
      exact mul_le_mul_of_nonneg_left hsq (by unfold probability; positivity)
    _ ≤ (diagonalMax:ℝ)/((R:ℝ)*(KQ:ℝ)^2) := by
      rw [show diagonalValue kernelUpper i =
          (((aliases i * kernelNumerator i^2 : ℕ) : ℝ)) / ((R:ℝ)*(KQ:ℝ)^2) by
        unfold diagonalValue probability kernelUpper
        push_cast
        field_simp]
      exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = diagonalRatio*(L:ℝ)^2*kappa := by
      unfold diagonalRatio kappa
      push_cast
      field_simp [ne_of_gt hL]
    _ < (33/100)*(L:ℝ)^2*kappa := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right diagonalRatio_lt (sq_pos_of_pos hL))
        (by unfold kappa; positivity)

def positiveValue (w : Tier → ℝ) : ℝ :=
  ∑ i : Tier, (classes i:ℝ) * (aliases i:ℝ)/(R:ℝ) * w i *
    (positiveFactor i:ℝ) / (2*(remainingAliases:ℝ))

theorem positive_kernelUpper_eq : positiveValue kernelUpper = positiveRatio := by
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  have hK : (KQ:ℝ) ≠ 0 := by norm_num [KQ]
  have hrem : (remainingAliases:ℝ) ≠ 0 := by
    rw [show remainingAliases = R-acceptedAliases by rfl, acceptedAliases_exact]
    norm_num [R]
  have hden : (positiveDenominator:ℝ) ≠ 0 := by
    unfold positiveDenominator
    push_cast
    positivity
  unfold positiveValue positiveRatio kernelUpper
  apply (eq_div_iff hden).2
  rw [Finset.sum_mul]
  unfold positiveNumerator positiveDenominator
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ((classes i:ℝ)*(aliases i:ℝ)*(kernelNumerator i:ℝ)*(positiveFactor i:ℝ)) *
        ((R:ℝ)*(R:ℝ)⁻¹) * ((KQ:ℝ)*(KQ:ℝ)⁻¹) *
        ((remainingAliases:ℝ)*(remainingAliases:ℝ)⁻¹) := by ring
    _ = _ := by
      rw [mul_inv_cancel₀ hR, mul_inv_cancel₀ hK, mul_inv_cancel₀ hrem]
      ring

theorem positive_value_lt {w : Tier → ℝ} (hw : KernelBounds w) :
    positiveValue w < 241/500 := by
  have hle : positiveValue w ≤ positiveValue kernelUpper := by
    unfold positiveValue
    apply Finset.sum_le_sum
    intro i hi
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hw.upper i) (by positivity)
  exact hle.trans_lt (positive_kernelUpper_eq.trans_lt positiveRatio_lt)

/-! ## Exact telescoping of true winner mass -/

/-- The list of exclusive accepted masses, in full 256-bit alias units. -/
def tierMasses : List ℕ := List.zipWith (·*·) classCounts aliasCounts

def survival (pfx : ℕ) : ℝ := 1 - (pfx:ℝ)/(R:ℝ)

def tierMass (i : Tier) : ℕ := classes i * aliases i
def prefixMass (i : Tier) : ℕ := (tierMasses.take i.val).sum

theorem tierMass_pos (i : Tier) : 0 < tierMass i := by
  revert i
  decide +kernel

theorem prefix_add_mass_le (i : Tier) :
    prefixMass i + tierMass i ≤ acceptedAliases := by
  revert i
  decide +kernel

theorem prefix_add_mass_lt_R (i : Tier) : prefixMass i + tierMass i < R :=
  (prefix_add_mass_le i).trans_lt acceptedAliases_bounds.2

theorem prefix_lt_R (i : Tier) : prefixMass i < R := by
  have h := prefix_add_mass_lt_R i
  omega

theorem survival_nonneg_of_le {c : ℕ} (hc : c ≤ R) : 0 ≤ survival c := by
  unfold survival
  apply sub_nonneg.mpr
  apply (div_le_one (by norm_num [R] : (0:ℝ)<R)).2
  exact_mod_cast hc

def Q : ℕ := R^2

def squareLower (n : ℕ) : ℕ := n^2 / Q
def squareUpper (n : ℕ) : ℕ := n^2 ⌈/⌉ Q

def iterateLower : ℕ → ℕ → ℕ
  | 0, n => n
  | s+1, n => squareLower (iterateLower s n)

def iterateUpper : ℕ → ℕ → ℕ
  | 0, n => n
  | s+1, n => squareUpper (iterateUpper s n)

theorem Q_pos : 0 < Q := by norm_num [Q,R]

theorem squareLower_ratio_le (n : ℕ) :
    (squareLower n : ℝ)/(Q:ℝ) ≤ ((n:ℝ)/(Q:ℝ))^2 := by
  have hn : squareLower n * Q ≤ n^2 := by
    unfold squareLower
    exact Nat.div_mul_le_self _ _
  have hn' : (squareLower n : ℝ)*(Q:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hn
  have hQ : (0:ℝ)<Q := by exact_mod_cast Q_pos
  rw [div_pow]
  apply (div_le_div_iff₀ hQ (sq_pos_of_pos hQ)).2
  calc
    (squareLower n:ℝ) * (Q:ℝ)^2 = ((squareLower n:ℝ)*(Q:ℝ))*(Q:ℝ) := by ring
    _ ≤ (n:ℝ)^2*(Q:ℝ) := mul_le_mul_of_nonneg_right hn' hQ.le

theorem squareUpper_ratio_ge (n : ℕ) :
    ((n:ℝ)/(Q:ℝ))^2 ≤ (squareUpper n : ℝ)/(Q:ℝ) := by
  have hn : n^2 ≤ Q * squareUpper n := by
    unfold squareUpper
    exact (ceilDiv_le_iff_le_mul Q_pos).mp le_rfl
  have hn' : (n:ℝ)^2 ≤ (Q:ℝ)*(squareUpper n:ℝ) := by exact_mod_cast hn
  have hQ : (0:ℝ)<Q := by exact_mod_cast Q_pos
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hQ) hQ).2
  calc
    (n:ℝ)^2*(Q:ℝ) ≤ ((Q:ℝ)*(squareUpper n:ℝ))*(Q:ℝ) :=
      mul_le_mul_of_nonneg_right hn' hQ.le
    _ = (squareUpper n:ℝ)*(Q:ℝ)^2 := by ring

theorem iterateLower_bound (s n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : (n:ℝ)/(Q:ℝ) ≤ x) :
    (iterateLower s n:ℝ)/(Q:ℝ) ≤ x^(2^s) := by
  induction s with
  | zero => simpa [iterateLower] using h
  | succ s ih =>
      calc
        (iterateLower (s+1) n:ℝ)/(Q:ℝ) =
            (squareLower (iterateLower s n):ℝ)/(Q:ℝ) := rfl
        _ ≤ (((iterateLower s n:ℝ)/(Q:ℝ)))^2 := squareLower_ratio_le _
        _ ≤ (x^(2^s))^2 := pow_le_pow_left₀ (by positivity) ih 2
        _ = x^(2^(s+1)) := by rw [← pow_mul, pow_succ]

theorem iterateUpper_bound (s n : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (h : x ≤ (n:ℝ)/(Q:ℝ)) :
    x^(2^s) ≤ (iterateUpper s n:ℝ)/(Q:ℝ) := by
  induction s with
  | zero => simpa [iterateUpper] using h
  | succ s ih =>
      calc
        x^(2^(s+1)) = (x^(2^s))^2 := by rw [← pow_mul, pow_succ]
        _ ≤ (((iterateUpper s n:ℝ)/(Q:ℝ)))^2 :=
          pow_le_pow_left₀ (pow_nonneg hx _) ih 2
        _ ≤ (squareUpper (iterateUpper s n):ℝ)/(Q:ℝ) := squareUpper_ratio_ge _
        _ = (iterateUpper (s+1) n:ℝ)/(Q:ℝ) := rfl

def baseNumerator (c : ℕ) : ℕ := (R-c)*R

theorem baseNumerator_ratio {c : ℕ} (hc : c ≤ R) :
    (baseNumerator c:ℝ)/(Q:ℝ) = survival c := by
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  unfold baseNumerator Q survival
  rw [Nat.cast_mul, Nat.cast_sub hc, Nat.cast_pow]
  field_simp [hR]

def powerLower (c : ℕ) : ℕ := iterateLower 20 (baseNumerator c)
def powerUpper (c : ℕ) : ℕ := iterateUpper 20 (baseNumerator c)

theorem powerLower_bound {c : ℕ} (hc : c ≤ R) :
    (powerLower c:ℝ)/(Q:ℝ) ≤ survival c ^ L := by
  have hs := survival_nonneg_of_le hc
  have h := iterateLower_bound 20 (baseNumerator c) hs (le_of_eq (baseNumerator_ratio hc))
  simpa [powerLower,L] using h

theorem powerUpper_bound {c : ℕ} (hc : c ≤ R) :
    survival c ^ L ≤ (powerUpper c:ℝ)/(Q:ℝ) := by
  have hs := survival_nonneg_of_le hc
  have h := iterateUpper_bound 20 (baseNumerator c) hs (le_of_eq (baseNumerator_ratio hc).symm)
  simpa [powerUpper,L] using h

theorem rounded_order (i : Tier) :
    powerLower (prefixMass i+tierMass i) ≤ powerUpper (prefixMass i) := by
  revert i
  decide +kernel

theorem rounded_kernel_integer (i : Tier) :
    R * (powerUpper (prefixMass i) - powerLower (prefixMass i+tierMass i)) * KQ ≤
      kernelNumerator i * tierMass i * Q := by
  revert i
  decide +kernel

def actualKernel (i : Tier) : ℝ :=
  kernel L (survival (prefixMass i)) (survival (prefixMass i+tierMass i))

theorem actualKernel_nonneg (i : Tier) : 0 ≤ actualKernel i := by
  unfold actualKernel
  apply kernel_nonneg
  · exact survival_nonneg_of_le (prefix_lt_R i).le
  · exact survival_nonneg_of_le (prefix_add_mass_lt_R i).le

theorem rounded_difference_le (i : Tier) :
    survival (prefixMass i)^L - survival (prefixMass i+tierMass i)^L ≤
      ((powerUpper (prefixMass i) - powerLower (prefixMass i+tierMass i):ℕ):ℝ)/(Q:ℝ) := by
  have hu := powerUpper_bound (prefix_lt_R i).le
  have hl := powerLower_bound (prefix_add_mass_lt_R i).le
  have ho := rounded_order i
  rw [Nat.cast_sub ho]
  rw [sub_div]
  linarith

theorem rounded_ratio_le (i : Tier) :
    ((powerUpper (prefixMass i) - powerLower (prefixMass i+tierMass i):ℕ):ℝ)/(Q:ℝ) ≤
      ((tierMass i:ℝ)/(R:ℝ))*((kernelNumerator i:ℝ)/(KQ:ℝ)) := by
  have hn := rounded_kernel_integer i
  have hn' :
      (R:ℝ) * ((powerUpper (prefixMass i) - powerLower (prefixMass i+tierMass i):ℕ):ℝ) * (KQ:ℝ) ≤
        (kernelNumerator i:ℝ) * (tierMass i:ℝ) * (Q:ℝ) := by
    exact_mod_cast hn
  have hR : (0:ℝ)<R := by norm_num [R]
  have hQ : (0:ℝ)<Q := by exact_mod_cast Q_pos
  have hK : (0:ℝ)<KQ := by norm_num [KQ]
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ hQ (mul_pos hR hK)).2
  nlinarith

theorem survival_sub (i : Tier) :
    survival (prefixMass i) - survival (prefixMass i+tierMass i) =
      (tierMass i:ℝ)/(R:ℝ) := by
  unfold survival
  have hR : (R:ℝ) ≠ 0 := by norm_num [R]
  push_cast
  field_simp [hR]
  ring

theorem actualKernel_le (i : Tier) : actualKernel i ≤ kernelUpper i := by
  have hp : 0 < (tierMass i:ℝ)/(R:ℝ) := by
    exact div_pos (by exact_mod_cast tierMass_pos i) (by norm_num [R])
  have hk := sub_mul_kernel L (survival (prefixMass i))
    (survival (prefixMass i+tierMass i))
  rw [survival_sub i] at hk
  have hprod :
      ((tierMass i:ℝ)/(R:ℝ))*actualKernel i ≤
        ((tierMass i:ℝ)/(R:ℝ))*kernelUpper i := by
    calc
      ((tierMass i:ℝ)/(R:ℝ))*actualKernel i =
          survival (prefixMass i)^L-survival (prefixMass i+tierMass i)^L := by
        exact hk
      _ ≤ ((powerUpper (prefixMass i) - powerLower (prefixMass i+tierMass i):ℕ):ℝ)/(Q:ℝ) :=
        rounded_difference_le i
      _ ≤ ((tierMass i:ℝ)/(R:ℝ))*((kernelNumerator i:ℝ)/(KQ:ℝ)) :=
        rounded_ratio_le i
      _ = ((tierMass i:ℝ)/(R:ℝ))*kernelUpper i := by rfl
  exact le_of_mul_le_mul_left hprod hp

theorem actualKernel_bounds : KernelBounds actualKernel where
  nonneg := actualKernel_nonneg
  upper := actualKernel_le

/-- The actual finite-difference kernels satisfy every checked moment envelope. -/
theorem actual_h_lt : hValue actualKernel < (2453/2500)*kappa :=
  h_value_lt actualKernel_bounds

theorem actual_c_lt : cValue actualKernel < (33/100)*(L:ℝ)*kappa :=
  c_value_lt actualKernel_bounds

theorem actual_a_lt : aValue actualKernel < (1/4)*(L:ℝ)*kappa^2 :=
  a_value_lt actualKernel_bounds

theorem actual_w_lt (i : Tier) : actualKernel i < (4/5)*(L:ℝ) :=
  w_value_lt actualKernel_bounds i

theorem actual_g_lt (i : Tier) : winner actualKernel i < (43/100)*(L:ℝ)*kappa :=
  winner_value_lt actualKernel_bounds i

theorem actual_diagonal_lt (i : Tier) :
    diagonalValue actualKernel i < (33/100)*(L:ℝ)^2*kappa :=
  diagonal_value_lt actualKernel_bounds i

theorem actual_positive_lt : positiveValue actualKernel < 241/500 :=
  positive_value_lt actualKernel_bounds

/-! ## Collision-aware availability -/

def replacementBase : ℝ :=
  1 - (acceptedAliases:ℝ)/(R:ℝ) + (L:ℝ)/(2:ℝ)^86

theorem replacementBase_nonneg : 0 ≤ replacementBase := by
  unfold replacementBase
  rw [acceptedAliases_exact]
  norm_num [R,L]

theorem replacementBase_lt_reference :
    replacementBase < 1-(8999:ℝ)/104857600 := by
  unfold replacementBase
  rw [acceptedAliases_exact]
  norm_num [R,L]

/-- With-replacement nonce collisions included, honest signing failure is strictly below `2^-129`. -/
theorem collisionAwareAvailability :
    replacementBase^L < ((2:ℝ)^129)⁻¹ := by
  have hpow : replacementBase^L < (1-(8999:ℝ)/104857600)^L :=
    pow_lt_pow_left₀ replacementBase_lt_reference replacementBase_nonneg (by norm_num [L])
  exact hpow.trans_le (by
    simpa only [L] using _root_.WeightedAvailability.empirical_failure)

end
end OptimalOTS.Chain18Compact
