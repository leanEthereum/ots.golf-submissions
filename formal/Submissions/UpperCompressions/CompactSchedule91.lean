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
  164024960163699652408379991726721,
  123812551046269987905283442794804,
  93458614277063469615433360309416,
  70546250690768666742095771324235,
  53251086314011190854923138364365,
  40196009540176720278835130233247,
  30341520727949099506896043114295,
  22902963545860282811027521450336,
  17288047779319824569861828379878,
  13049688977080929127606447403295,
  9850409883120740061597303687320,
  7435469182164581966103032055726,
  5612577981378931599449476695740,
  4236588986189022995954295599125,
  3197939269515050707765757532129,
  2413926406800290498932176660134,
  1822123351068925418711398063744,
  1375407715921449558562660617044,
  1038209679100822631455490677203,
  783679750138102926472046687504,
  591550888493518227659548603168,
  446524745368120777233864847323,
  337053535074901140549844492685,
  254420543417705556947562066763,
  192046059188426081201012745206,
  144963463994394813130507563089,
  109423764337802892018536411590,
  82597076983250259722482928362,
  62347298487928505959079768099,
  47062017013478564806519472189,
  35524123176471181034058563836,
  26814896962275772011947955689,
  20240853997650070542061788224,
  15278526310075644131442091754,
  11532780732199452064829994349,
  8705356043502894475566726415,
  6571113608221618458394145917,
  4960110456303926265216652138,
  3744067367195502392838457368,
  2826154469450559166246827480,
  2133281027492095688034045750,
  1610275483810185274597270094,
  1215492337442512142372298847,
  917496052272263368162227716,
  692557947913361037047078088,
  522766760316760453724107626,
  394602423207794317163559076,
  297859505859122693908675781,
  224834584448679041204448631,
  169712840257472441308579325,
  128105041638106486742771756,
  96698041185863677354776488,
  72990958347838655369593162,
  55096040533452094123985986,
  41588345915148199610023268,
  31392278614689768541378227,
  23695941404869290788623746,
  17886486076218415615688996,
  13501313596995699714241438,
  10191238265793536950466619,
  7692682713650944348162697,
  5806689713321622166050600,
  4383079556824461516069998,
  3308491490200212306862075,
  2497356971786263653204274,
  1885085974066272296482611,
  1422923768444483927064039,
  1074068648942525695598899,
  810741456541869183762325,
  611973555717962366854223,
  461937123564902546611682,
  348684795179153933206937,
  263198305228229241254927,
  198670370433139118894663,
  149962630262218244993579,
  113196482358622094944621,
  85444231423438951930878,
  64495958088459992885835,
  48683543789942020750133,
  36747838912348338985145,
  27738396916959672114592,
  20937790362656760252428,
  15804482156461117500573,
  11929702906495592404481,
  9004900543677324815501,
  6797170239851136679356,
  5130708115450035260383,
  3872811900400215953457,
  2923313783450822423584,
  2206603988738446102182,
  1665609917070531146304,
  1257251410492436226855,
  949010242120843122799,
  716340658869281717540,
  540714777718956197646,
  408147189619609718443,
  308081284482973312067,
  232548614669085610119,
  175534356510213534298,
  132498341088936344214,
  100013513544278273571,
  75493031082147821004,
  56984268225833815208,
  43013325716476593322,
  32467661121650067538,
  24507494877218942937,
  18498936904591566546,
  13963508578820116764,
  10540040404247715554,
  7955911247747268885,
  6005338860522304701,
  4532992923736839673,
  3421625693962201252,
  2582735252398328623,
  1949517853229955456,
  1471548151537237690,
  1110763685468977640,
  838433847711093030,
  632871978180755698,
  477708386204864645,
  360586778501031771,
  272180286059244929,
  205448733446982451,
  155078004792281867,
  117056861524439370,
  88357512599582903,
  66694500032493118,
  50342699024809220,
  37999939446912318,
  28683308762723692,
  21650878643659839,
  16342622086819848,
  12335816054721158,
  9311378184319116,
  7028456830410338,
  5305250950498063,
  4004532442869819,
  3022718023296877,
  2281620388896765,
  1722221779660306,
  1299974099637027,
  981251325862882,
  740671694524301,
  559076417864428,
  422003967692363,
  318538425490072,
  240440187701202,
  181489800011474,
  136992666878043,
  103405193819532,
  78052590251957,
  58915860032793,
  44471016636576,
  33567718796970,
  25337661704680,
  19125428441149,
  14436294955887,
  10896831997580,
  8225166500709,
  6208534165760]

def aliasCounts : List ℕ := [
  378696736515726325743963239398072380927,
  501691602315033551934600955301536299764,
  664633405936979084835247093926592784645,
  880496362498301124336109723198307249496,
  1166468544037409818814162636330078377063,
  1545320489065691086986329589045671323481,
  2047218320995267897731817227330759886803,
  2712125747252586779821739014363380998796,
  3592986201450614860688740534684998735195,
  4759938511194285333022885053480699525810,
  6305901770397801335707973793116284283767,
  8353974120437711552792946037051189958134,
  11067234580472432849009501463778008373843,
  14661728414913003849285303600734364648811,
  19423670021893370450596913824771971702618,
  25732233155960518696894382629784554372297,
  34089743202443281932848882975668223739876,
  45161675626852847787464371581445511308410,
  59829645563420808545707455023899571187190,
  79261607959333916782778578058584191407908,
  105004858126919526504832378114332338434213,
  139109238100356729920978329286644028429138,
  184290359415193541804491188556487845928230,
  244145839352029054839111362767477855828565,
  323441769040260331767253288528884305586089,
  428492224244288568296950312107970056690959,
  567662038470520862382628160297971811460986,
  752032873193701871472549076880763896316996,
  996285623075420501963244512242948380122027,
  1319869420456949997853693874282560436910485,
  1748550324874911990332605640826854475491438,
  2316463017124468278614202806667224736997711,
  3068828870971877246492706320883945380399522,
  4065556838433558227844622515391030290371719,
  5386013881950289601409444716428003666149232,
  7135344816536729972482850261188335861190441,
  9452844802956593349807512340038638819617965,
  12523051183703113467828979492813145406692925,
  16590437892586029363684368787354019890229347,
  21978882538996946488244264430504009530336981,
  29117456312888540675527532093496183505814800,
  38574590339125537701881024589403389102391517,
  51103339122491914162878668327996148654015043,
  67701345381573890155781526626599833342185227,
  89690281236777816952038132309199718676638301,
  118821091615460116849827819533341228265670802,
  157413420364135624909649770960141220058565383,
  208540321524919445729430734150014984688349812,
  276272964292527102313720871767419097710222554,
  366004817472142474321090324544450227810024758,
  484881128227493255833669071828136131248690032,
  642367894523553119303833996790507403173874493,
  851005638603927037688433674227970693237553054,
  1127408004635122834275603614887371810345110183,
  1493584699132983669109326598083708171418110910,
  1978694120408593578292357000391802128808406340,
  2621365239717839801525515572588825023118108130,
  3472773626771953443644796257330383322023053847,
  4600716565456046304946694415626583876394650188,
  6095011764135067745719405316949749034701236122,
  8074649564174599617302448672343250232827038164,
  10697268183386845888961272003772028463837812858,
  14171706517259265427395349222901797920049006490,
  18774634090824323469877659813431082032988584311,
  24872582423283317860191340304727812214926574908,
  32951132190075552959885536019052394696435930506,
  43653580394555444127443275584255485838612784426,
  57832166670418231002945536919745032637984658430,
  76615937941625694210583381412096897748653760978,
  101500655609606240498716549062099593448191938654,
  134467904726405399267790310039911729937894535631,
  178142890025359650873273084172946575966049902597,
  236003484396497834245479273606103517213039602463,
  312657176737985740090627175502442553569513287433,
  414207973096378653263368386121002915243166428075,
  548742468200768823855064821585129148189158206657,
  726973794325401003802718258906005754261955135988,
  963094726586117558323881926285824813797406991555,
  1275907879449567290193002676168500002141618004373,
  1690322994755547182756530265087623759416404618877,
  2239340554072776734149684491960519523218816130770,
  2966679675611830772149411189487826223900769623090,
  3930259562204080520775661150476705312374967810900,
  5206811737725148822589941396014368937020060088496,
  6897990357564673664674769651244566463932024868598,
  9138467175198403836978052748491156349550157102494,
  12106655791637574396561795441947491756777350554107,
  16038919193234260292779201606424645857126579024146,
  21248391969674444805188867445622530050298166168714,
  28149916087402574872632739623747642475711608711247,
  37293075938430997401279968475700969195559735504534,
  49405963360013879726546649764761701625579847281957,
  65453157789213311886057152958145775460668257675345,
  86712538723074196206611389986403825317077152739080,
  114877047346763206602146208584715389505690911120453,
  152189500995967854686904366355103518097504201468408,
  201621196254613821814996557234769783983959529610850,
  267108523564008877000241484747161850380543492011639,
  353866435927606269526246143624009479152680437905787,
  468803734526920482606026940896087274825336335870667,
  621073242203565052846537647925539210429419369937967,
  822800677502586845525653471607026208768260947462842,
  1090050272733956365410932364482516586657370546052430,
  1444104032563126343604487311336106615649711354187138,
  1913156506358109870547330483535171773673506615820591,
  2534560036932009355140589882615902924268825900217577,
  3357799285519889265600823633867088799289309603964614,
  4448431908820705886128931226339625306451097285116324,
  5893309203642328820491990635719662565647397526654783,
  7807492465266408708813399398232873528520249765618098,
  10343415844432908381620884925995722891719115676562384,
  13703025388777590496215126146918576996929219895340841,
  18153860964606512363517749887600861841549063972765751,
  24050361748628475609984724029382988767290362324072326,
  31862091961969948782348528987773074955137333063295981,
  42211134617801345484186045525925292296790797709636616,
  55921631156755975040781888300542014336855256611120606,
  74085412093857720801546877063071657666800818684178616,
  98148945225339228062239853674358571264998294012388664,
  130028525591922153009158721397526912714280309700019495,
  172262880462039287562163358750897540801647025566033123,
  228215342192690885562505900689645986791346281511899179,
  302341689232873705744014512825352121055977282380631888,
  400544985114526915518516793082605520107936094237528546,
  530645673497289418898467157817558586852324534164726298,
  703004365940110168956174586694220074996162577127076724,
  931346919024098070277554210907831490537224583787142227,
  1233857507133338872907672854965021512358816315046813166,
  1634626739547667401541947023766141057424665625408110629,
  2165570145165383911834549729363257764220054732736817971,
  2868969806881477513000622638046921467435326852539987255,
  3800841553523454690313622998352247762067407518114351083,
  5035395862387407651724475416954114532333977798922241633,
  6670947725624701995510995599627740584560621116014895592,
  8837746125487493535230622685383096508339121675233312985,
  11708346636323316588103283357533302633527047658315031650,
  15511353199725933037672813891913951377949475849424731384,
  20549623432411830870658978317510301081131468509284238989,
  27224387292204191338431935117720518360049533403092845774,
  36067199854694025222670935542624022470715766606261825709,
  47782272845634962272334088749436738984037668295688801471,
  63302556117814605609689954041889056453999354282037385453,
  83864035280852890977532551916425652645132803795304353610,
  111104162394089187984681303717504398083285793332246577731,
  147192258548613597230518562260765917751453999098031070924,
  195002273353834533400020438061996485824720326750033811543,
  258341659582744317630119468130417806487876146946357802515,
  342254590159821901392910269689596752201179061384040042175,
  453423665198176366794047435587153523874109721950652134953,
  600702100414052516012261745964076831988778034349843909191,
  795818779627978544058386950838841197960991032262684191270,
  1054312320766276010432917614210614285342712581812264223947,
  1396768543178004791813868709606003635849214919110092799522,
  1850459886679042590870080269226682519987531258308077184832,
  2451517343829796769201846036196330998557027528561824241374,
  3247807875899450587027180554811089953004056122129508671658,
  4302746467214900290910077640655686520281296566653861980603,
  5700346406635425084186902345950229640069658454723542811057,
  7551909996686482869284419519795809073594407130403383851380,
  10004892533841980679700889983573208328261029071526524576520]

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
  1]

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
    familyCardinality = 669050914044983893236792567684378 := by
  decide +kernel

theorem acceptedAliases_exact :
    acceptedAliases =
      9938514739378411853906048441678916651530007895366189201492091404129808872 := by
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
    gMax = 367160906441770529045347120297051509288901702321665265492298122634817 := by
  decide +kernel

theorem diagonalMax_exact :
    diagonalMax =
      355976479912296179747112691356616714557666971409975856565041784706747875870814967926373585364891007 := by
  decide +kernel

theorem cNumerator_exact :
    cNumerator =
      38798959321086137774439775325286277314419161160765781733381507855102850269126798737772840174034802519257331164349468209395605949813589190975526057471742368596542556180224 := by
  decide +kernel

theorem aNumerator_exact :
    aNumerator =
      19463750953846329026658236079968324216673029020432667961338044361717282766465373184799255027042148161708053849155611267890186681249061943827170959072450769370595204712751218941467088478961339505320180682701394 := by
  decide +kernel

theorem hNumerator_exact :
    hNumerator =
      93026603409154634912983965629545215874549545010011354189193199622652134410714487416198892165495698566285179269709769997695486223606993468926 := by
  decide +kernel

theorem positiveNumerator_exact :
    positiveNumerator =
      15447658837249489901714980494415689581033482160379269026061365734524197688055535487170618752656483237161377285124077473291915401225702103626018731307462754090005710451799596511584 := by
  decide +kernel

theorem positiveDenominator_exact :
    positiveDenominator =
      32415307914866185062370005781725725461396840846656639301900022711761667731618963068874008189626553122005899344137460887020925425892678264970489387009172053936204685676720536158208 := by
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

theorem gRatio_lt : gRatio < 213/500 := by
  unfold gRatio
  rw [gMax_exact]
  norm_num [L,R,KQ]

theorem diagonalRatio_lt : diagonalRatio < 163/500 := by
  unfold diagonalRatio
  rw [diagonalMax_exact]
  norm_num [L,R,KQ]

theorem cRatio_lt : cRatio < 161/500 := by
  unfold cRatio
  rw [cNumerator_exact]
  norm_num [L,R,KQ]

theorem aRatio_lt : aRatio < 1/4 := by
  unfold aRatio
  rw [aNumerator_exact]
  norm_num [L,R,KQ]

/-- The finite schedule certificate's `H / κ` bound. -/
theorem hRatio_lt : hRatio < 977/1000 := by
  unfold hRatio
  rw [hNumerator_exact]
  norm_num [R,KQ]

theorem positiveRatio_lt : positiveRatio < 477/1000 := by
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
    hValue w < (977/1000)*kappa := by
  apply (h_le_kernelUpper hw).trans_lt
  rw [h_kernelUpper_eq]
  rw [show (hNumerator:ℝ)/((R:ℝ)^2*(KQ:ℝ)) = hRatio*kappa by
    unfold hRatio kappa
    push_cast
    field_simp]
  exact mul_lt_mul_of_pos_right hRatio_lt (by unfold kappa; positivity)

theorem c_value_lt {w : Tier → ℝ} (hw : KernelBounds w) :
    cValue w < (161/500)*(L:ℝ)*kappa := by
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
    winner w i < (213/500)*(L:ℝ)*kappa := by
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
    _ < (213/500)*(L:ℝ)*kappa := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right gRatio_lt hL)
        (by unfold kappa; positivity)

def diagonalValue (w : Tier → ℝ) (i : Tier) : ℝ := probability i * w i ^ 2

theorem diagonal_value_lt {w : Tier → ℝ} (hw : KernelBounds w) (i : Tier) :
    diagonalValue w i < (163/500)*(L:ℝ)^2*kappa := by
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
    _ < (163/500)*(L:ℝ)^2*kappa := by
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
    positiveValue w < 477/1000 := by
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
theorem actual_h_lt : hValue actualKernel < (977/1000)*kappa :=
  h_value_lt actualKernel_bounds

theorem actual_c_lt : cValue actualKernel < (161/500)*(L:ℝ)*kappa :=
  c_value_lt actualKernel_bounds

theorem actual_a_lt : aValue actualKernel < (1/4)*(L:ℝ)*kappa^2 :=
  a_value_lt actualKernel_bounds

theorem actual_w_lt (i : Tier) : actualKernel i < (4/5)*(L:ℝ) :=
  w_value_lt actualKernel_bounds i

theorem actual_g_lt (i : Tier) : winner actualKernel i < (213/500)*(L:ℝ)*kappa :=
  winner_value_lt actualKernel_bounds i

theorem actual_diagonal_lt (i : Tier) :
    diagonalValue actualKernel i < (163/500)*(L:ℝ)^2*kappa :=
  diagonal_value_lt actualKernel_bounds i

theorem actual_positive_lt : positiveValue actualKernel < 477/1000 :=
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
