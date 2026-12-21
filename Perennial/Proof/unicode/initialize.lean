/-
The proof of `unicode.initialize'`.
-/
module

public import Perennial.Spec.unicode.initialize
public import Perennial.Proof.unicode.LetChain

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

omit package_sem in
/-- `wp_slice_literal` with the literal's size given as `n` (`go.arrayLiteralSize kvs = n`, by
`rfl` for a concrete literal), so that `wp_pures` steps the array literal in one step. -/
private theorem wp_slice_literal_size {s : Stuckness} {E : CoPset} {V : Type} [ZeroVal V]
    [TypedPointsto (GF := GF) V] {st t : go.GoType} [IntoValTyped (GF := GF) V t]
    [st ↓u go.SliceType t] (n : Int) (l : List V) (kvs : List keyed_element)
    (hn : go.arrayLiteralSize kvs = n) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (CompositeLiteral (go.ArrayType n t))))
          (Val (LiteralValueV kvs))) @ s; E
      {{ v, ⌜v = #(array.mk n l)⌝ ∗
        (∀ sl_ptr : Loc,
          (slice.mk sl_ptr (W64 n) (W64 n) ↦* l ∗
            ownSliceCap V (slice.mk sl_ptr (W64 n) (W64 n)) (DFrac.own 1)) -∗
          Φ #(slice.mk sl_ptr (W64 n) (W64 n))) }} ⊢
    WP (App (Val (GoInstruction (CompositeLiteral st))) (Val (LiteralValueV kvs))) @ s; E {{ Φ }} := by
  subst hn
  exact wp_slice_literal l kvs Φ

/-- The variables of the run of `let:`s of `_CaseRanges`' literal. -/
def unicode.caseRangesLetNames : List String :=
  ["$v0", "$v1", "$v2", "$v3", "$v4", "$v5", "$v6", "$v7", "$v8", "$v9", "$v10", "$v11", "$v12",
   "$v13", "$v14", "$v15", "$v16", "$v17", "$v18", "$v19", "$v20", "$v21", "$v22", "$v23", "$v24",
   "$v25", "$v26", "$v27", "$v28", "$v29", "$v30", "$v31", "$v32", "$v33", "$v34", "$v35", "$v36",
   "$v37", "$v38", "$v39", "$v40", "$v41", "$v42", "$v43", "$v44", "$v45", "$v46", "$v47", "$v48",
   "$v49", "$v50", "$v51", "$v52", "$v53", "$v54", "$v55", "$v56", "$v57", "$v58", "$v59", "$v60",
   "$v61", "$v62", "$v63", "$v64", "$v65", "$v66", "$v67", "$v68", "$v69", "$v70", "$v71", "$v72",
   "$v73", "$v74", "$v75", "$v76", "$v77", "$v78", "$v79", "$v80", "$v81", "$v82", "$v83", "$v84",
   "$v85", "$v86", "$v87", "$v88", "$v89", "$v90", "$v91", "$v92", "$v93", "$v94", "$v95", "$v96",
   "$v97", "$v98", "$v99", "$v100", "$v101", "$v102", "$v103", "$v104", "$v105", "$v106", "$v107",
   "$v108", "$v109", "$v110", "$v111", "$v112", "$v113", "$v114", "$v115", "$v116", "$v117",
   "$v118", "$v119", "$v120", "$v121", "$v122", "$v123", "$v124", "$v125", "$v126", "$v127",
   "$v128", "$v129", "$v130", "$v131", "$v132", "$v133", "$v134", "$v135", "$v136", "$v137",
   "$v138", "$v139", "$v140", "$v141", "$v142", "$v143", "$v144", "$v145", "$v146", "$v147",
   "$v148", "$v149", "$v150", "$v151", "$v152", "$v153", "$v154", "$v155", "$v156", "$v157",
   "$v158", "$v159", "$v160", "$v161", "$v162", "$v163", "$v164", "$v165", "$v166", "$v167",
   "$v168", "$v169", "$v170", "$v171", "$v172", "$v173", "$v174", "$v175", "$v176", "$v177",
   "$v178", "$v179", "$v180", "$v181", "$v182", "$v183", "$v184", "$v185", "$v186", "$v187",
   "$v188", "$v189", "$v190", "$v191", "$v192", "$v193", "$v194", "$v195", "$v196", "$v197",
   "$v198", "$v199", "$v200", "$v201", "$v202", "$v203", "$v204", "$v205", "$v206", "$v207",
   "$v208", "$v209", "$v210", "$v211", "$v212", "$v213", "$v214", "$v215", "$v216", "$v217",
   "$v218", "$v219", "$v220", "$v221", "$v222", "$v223", "$v224", "$v225", "$v226", "$v227",
   "$v228", "$v229", "$v230", "$v231", "$v232", "$v233", "$v234", "$v235", "$v236", "$v237",
   "$v238", "$v239", "$v240", "$v241", "$v242", "$v243", "$v244", "$v245", "$v246", "$v247",
   "$v248", "$v249", "$v250", "$v251", "$v252", "$v253", "$v254", "$v255", "$v256", "$v257",
   "$v258", "$v259", "$v260", "$v261", "$v262", "$v263", "$v264", "$v265", "$v266", "$v267",
   "$v268", "$v269", "$v270", "$v271", "$v272", "$v273", "$v274", "$v275", "$v276", "$v277",
   "$v278", "$v279", "$v280", "$v281", "$v282", "$v283", "$v284", "$v285", "$v286", "$v287",
   "$v288", "$v289", "$v290", "$v291", "$v292", "$v293", "$v294", "$v295", "$v296", "$v297",
   "$v298", "$v299", "$v300", "$v301", "$v302", "$v303", "$v304", "$v305", "$v306", "$v307",
   "$v308", "$v309", "$v310", "$v311", "$v312", "$v313", "$v314", "$v315", "$v316", "$v317",
   "$v318", "$v319", "$v320", "$v321", "$v322", "$v323", "$v324", "$v325", "$v326", "$v327",
   "$v328", "$v329", "$v330", "$v331", "$v332", "$v333", "$v334", "$v335", "$v336", "$v337",
   "$v338", "$v339", "$v340", "$v341", "$v342", "$v343", "$v344", "$v345", "$v346", "$v347",
   "$v348", "$v349", "$v350", "$v351", "$v352", "$v353", "$v354", "$v355", "$v356", "$v357",
   "$v358", "$v359", "$v360", "$v361", "$v362", "$v363", "$v364", "$v365", "$v366", "$v367",
   "$v368", "$v369", "$v370", "$v371", "$v372", "$v373", "$v374", "$v375", "$v376", "$v377",
   "$v378", "$v379", "$v380", "$v381", "$v382", "$v383", "$v384", "$v385", "$v386", "$v387",
   "$v388", "$v389", "$v390", "$v391", "$v392", "$v393", "$v394", "$v395", "$v396", "$v397",
   "$v398", "$v399", "$v400", "$v401", "$v402", "$v403", "$v404", "$v405", "$v406", "$v407",
   "$v408", "$v409", "$v410", "$v411", "$v412", "$v413", "$v414", "$v415", "$v416", "$v417",
   "$v418", "$v419", "$v420", "$v421", "$v422", "$v423", "$v424", "$v425", "$v426", "$v427",
   "$v428", "$v429", "$v430", "$v431", "$v432", "$v433", "$v434", "$v435", "$v436", "$v437",
   "$v438", "$v439", "$v440", "$v441", "$v442", "$v443", "$v444", "$v445", "$v446", "$v447",
   "$v448", "$v449", "$v450", "$v451", "$v452", "$v453", "$v454", "$v455", "$v456", "$v457",
   "$v458", "$v459", "$v460", "$v461", "$v462", "$v463", "$v464", "$v465", "$v466", "$v467",
   "$v468", "$v469", "$v470", "$v471", "$v472", "$v473", "$v474", "$v475", "$v476", "$v477",
   "$v478", "$v479", "$v480", "$v481", "$v482", "$v483", "$v484", "$v485", "$v486", "$v487",
   "$v488", "$v489", "$v490", "$v491", "$v492", "$v493", "$v494", "$v495", "$v496", "$v497",
   "$v498", "$v499", "$v500", "$v501", "$v502", "$v503", "$v504", "$v505", "$v506", "$v507",
   "$v508", "$v509", "$v510", "$v511", "$v512", "$v513", "$v514", "$v515", "$v516", "$v517",
   "$v518", "$v519", "$v520", "$v521", "$v522", "$v523", "$v524", "$v525", "$v526", "$v527",
   "$v528", "$v529", "$v530", "$v531", "$v532", "$v533", "$v534", "$v535", "$v536", "$v537",
   "$v538", "$v539", "$v540", "$v541", "$v542", "$v543", "$v544", "$v545", "$v546", "$v547",
   "$v548", "$v549", "$v550", "$v551", "$v552", "$v553", "$v554", "$v555", "$v556", "$v557",
   "$v558", "$v559", "$v560", "$v561", "$v562", "$v563", "$v564", "$v565", "$v566", "$v567",
   "$v568", "$v569", "$v570", "$v571", "$v572", "$v573", "$v574", "$v575", "$v576", "$v577",
   "$v578", "$v579", "$v580", "$v581", "$v582", "$v583", "$v584", "$v585", "$v586", "$v587",
   "$v588", "$v589", "$v590", "$v591", "$v592", "$v593", "$v594", "$v595", "$v596", "$v597",
   "$v598", "$v599", "$v600", "$v601", "$v602", "$v603", "$v604", "$v605", "$v606", "$v607",
   "$v608", "$v609", "$v610", "$v611", "$v612", "$v613", "$v614", "$v615", "$v616", "$v617",
   "$v618", "$v619", "$v620", "$v621", "$v622", "$v623", "$v624", "$v625", "$v626", "$v627",
   "$v628", "$v629", "$v630", "$v631", "$v632", "$v633", "$v634", "$v635", "$v636", "$v637",
   "$v638", "$v639", "$v640", "$v641", "$v642", "$v643", "$v644", "$v645", "$v646", "$v647",
   "$v648", "$v649", "$v650", "$v651", "$v652", "$v653", "$v654", "$v655", "$v656", "$v657",
   "$v658", "$v659", "$v660", "$v661", "$v662", "$v663", "$v664", "$v665", "$v666", "$v667",
   "$v668", "$v669", "$v670", "$v671", "$v672", "$v673", "$v674", "$v675", "$v676", "$v677",
   "$v678", "$v679", "$v680", "$v681", "$v682", "$v683", "$v684", "$v685", "$v686", "$v687",
   "$v688", "$v689", "$v690", "$v691", "$v692", "$v693", "$v694", "$v695", "$v696", "$v697",
   "$v698", "$v699", "$v700", "$v701", "$v702", "$v703", "$v704", "$v705", "$v706", "$v707",
   "$v708", "$v709", "$v710", "$v711", "$v712", "$v713", "$v714", "$v715", "$v716", "$v717",
   "$v718", "$v719", "$v720", "$v721", "$v722", "$v723", "$v724", "$v725", "$v726", "$v727",
   "$v728", "$v729", "$v730", "$v731", "$v732", "$v733", "$v734", "$v735", "$v736", "$v737",
   "$v738", "$v739", "$v740", "$v741", "$v742", "$v743", "$v744", "$v745", "$v746", "$v747",
   "$v748", "$v749", "$v750", "$v751", "$v752", "$v753", "$v754", "$v755", "$v756", "$v757",
   "$v758", "$v759", "$v760", "$v761", "$v762", "$v763", "$v764", "$v765", "$v766", "$v767",
   "$v768", "$v769", "$v770", "$v771", "$v772", "$v773", "$v774", "$v775", "$v776", "$v777",
   "$v778", "$v779", "$v780", "$v781", "$v782", "$v783", "$v784", "$v785", "$v786", "$v787",
   "$v788", "$v789", "$v790", "$v791", "$v792", "$v793", "$v794", "$v795", "$v796", "$v797",
   "$v798", "$v799", "$v800", "$v801", "$v802", "$v803", "$v804", "$v805", "$v806", "$v807",
   "$v808", "$v809", "$v810", "$v811", "$v812", "$v813", "$v814", "$v815", "$v816", "$v817",
   "$v818", "$v819", "$v820", "$v821", "$v822", "$v823", "$v824", "$v825", "$v826", "$v827",
   "$v828", "$v829", "$v830", "$v831", "$v832", "$v833", "$v834", "$v835", "$v836", "$v837",
   "$v838", "$v839", "$v840", "$v841", "$v842", "$v843", "$v844", "$v845", "$v846", "$v847",
   "$v848", "$v849", "$v850", "$v851", "$v852", "$v853", "$v854", "$v855", "$v856", "$v857",
   "$v858", "$v859", "$v860", "$v861", "$v862", "$v863", "$v864", "$v865", "$v866", "$v867",
   "$v868", "$v869", "$v870", "$v871", "$v872", "$v873", "$v874", "$v875", "$v876", "$v877",
   "$v878", "$v879", "$v880", "$v881", "$v882", "$v883", "$v884", "$v885", "$v886", "$v887",
   "$v888", "$v889", "$v890", "$v891", "$v892", "$v893", "$v894", "$v895", "$v896", "$v897",
   "$v898", "$v899", "$v900", "$v901", "$v902", "$v903", "$v904", "$v905", "$v906", "$v907",
   "$v908", "$v909", "$v910", "$v911", "$v912", "$v913", "$v914", "$v915", "$v916", "$v917",
   "$v918", "$v919", "$v920", "$v921", "$v922", "$v923", "$v924", "$v925", "$v926", "$v927",
   "$v928", "$v929", "$v930", "$v931", "$v932", "$v933", "$v934", "$v935", "$v936", "$v937",
   "$v938", "$v939", "$v940", "$v941", "$v942", "$v943", "$v944", "$v945", "$v946", "$v947",
   "$v948", "$v949", "$v950", "$v951", "$v952", "$v953", "$v954", "$v955", "$v956", "$v957",
   "$v958", "$v959", "$v960", "$v961", "$v962", "$v963", "$v964", "$v965", "$v966", "$v967",
   "$v968", "$v969", "$v970", "$v971", "$v972", "$v973", "$v974", "$v975", "$v976", "$v977",
   "$v978", "$v979", "$v980", "$v981", "$v982", "$v983"]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unicode.initialize'.wp_proof :
    unicode.initialize'.spec (GF := GF) (hG := hG) := by
  intro get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_pure
  wp_apply wp_GlobalAlloc (V := GoSlice) unicode.caseOrbit
    (go.GoType.SliceType unicode.foldPair.ty) as HO
  wp_apply wp_GlobalAlloc (V := GoArray w16 128) unicode.asciiFold
    (go.GoType.ArrayType 128 go.uint16) as HA
  wp_apply wp_GlobalAlloc (V := GoSlice) unicode._CaseRanges
    (go.GoType.SliceType unicode.CaseRange.ty) as HR_
  -- `wp_apply_core`: the literals are stepped one pure step at a time (`wp_pure`), much faster
  -- here than `wp_auto`
  wp_apply_core wp_GlobalAlloc (V := GoSlice) unicode.CaseRanges
    (go.GoType.SliceType unicode.CaseRange.ty)
  iintro HR
  wp_pure
  wp_apply wp_GlobalAlloc (V := Loc) unicode.White_Space
    (go.GoType.PointerType unicode.RangeTable.ty) as HW
  wp_apply wp_GlobalAlloc (V := Loc) unicode._White_Space
    (go.GoType.PointerType unicode.RangeTable.ty) as HW_
  -- `_White_Space`'s literal, and `White_Space = _White_Space`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal_size (V := unicode.Range16) (t := unicode.Range16.ty) 7
    unicode.whiteSpaceVal _ (by rfl)
  iapply (unicode.wp_array_lit_lits 7 unicode.Range16.ty
    (unicode.whiteSpaceTab.map fun t => unicode.r16Lit #t.1 #t.2.1 #t.2.2)
    unicode.whiteSpaceVal _ (by rfl) (by rfl) (by rfl) (by decide) ?_)
  · intro j h1 h2 Ψ
    have e1 : unicode.whiteSpaceVal[j] =
        unicode.Range16.mk (unicode.whiteSpaceTab[j]'(by simpa using h1)).1
          (unicode.whiteSpaceTab[j]'(by simpa using h1)).2.1
          (unicode.whiteSpaceTab[j]'(by simpa using h1)).2.2 := by
      simp only [unicode.whiteSpaceVal, List.getElem_map]
    have h := unicode.wp_r16Lit (unicode.whiteSpaceTab[j]'(by simpa using h1)).1
      (unicode.whiteSpaceTab[j]'(by simpa using h1)).2.1
      (unicode.whiteSpaceTab[j]'(by simpa using h1)).2.2 Ψ
    rw [← e1] at h
    simp only [List.getElem_map]
    exact h
  isplitr
  · ipureintro
    rfl
  iintro %slW ⟨HslW, -⟩
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_alloc_auto
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_store
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_load
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  wp_store
  wp_pure
  wp_pure
  wp_pure
  wp_pure
  -- `_CaseRanges`' literal: a run of 984 `let:`s, stepped at once (`LetChain.lean`), then an array
  -- literal of 328 struct literals
  wp_bind (Let (BNamed "$v0") _ _)
  iapply unicode.wp_table_cr _ unicode.caseRangesLetVals unicode.caseRangesLetNames _ ?_ ?_ ?_ ?_
  all_goals first
    | (focus
        repeat' first
          | exact unicode.ChainEval.nil
          | apply unicode.ChainEval.cons
          | (intro Ψ; iintro H; wp_pures; iexact H)
          | exact isPanic_intoVal _
          | rfl
          | (intro σ; rfl)
        done)
    | (exact unicode.nodup_of_namesSorted (by decide +kernel); done)
    | skip
  wp_pure
  unfold unicode.caseRangesLetVals
  rw [unicode.crKesV_flatMap, show (unicode.caseRangesTab.map fun t => KeyedElement none
      (ElementLiteralValue (unicode.crLit #t.1 #t.2.1 #(unicode.dArr t)))) =
      (unicode.caseRangesTab.map fun t => unicode.crLit #t.1 #t.2.1 #(unicode.dArr t)).map
        unicode.litKE by rw [List.map_map]; rfl]
  iapply wp_slice_literal_size (V := unicode.CaseRange) (t := unicode.CaseRange.ty) 328
    unicode.caseRangesVal _ (by rfl)
  iapply (unicode.wp_array_lit_lits 328 unicode.CaseRange.ty
    (unicode.caseRangesTab.map fun t => unicode.crLit #t.1 #t.2.1 #(unicode.dArr t))
    unicode.caseRangesVal _ rfl (by simp [unicode.caseRangesVal]) (by rfl) (by decide) ?_)
  · intro j h1 h2 Ψ
    have hj : j < unicode.caseRangesTab.length := by simpa using h1
    have e1 : unicode.caseRangesVal[j] = unicode.CaseRange.mk unicode.caseRangesTab[j].1
        unicode.caseRangesTab[j].2.1 (unicode.dArr unicode.caseRangesTab[j]) := by
      simp only [unicode.caseRangesVal, List.getElem_map, unicode.CaseRange.ofT, unicode.dArr_eq]
    have h := unicode.wp_crLit unicode.caseRangesTab[j].1 unicode.caseRangesTab[j].2.1
      (unicode.dArr unicode.caseRangesTab[j]) Ψ
    rw [← e1] at h
    simp only [List.getElem_map]
    exact h
  isplitr
  · ipureintro
    rfl
  iintro %slR ⟨HslR, -⟩
  wp_auto
  -- `caseOrbit`
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType _))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal_size (V := unicode.foldPair) (t := unicode.foldPair.ty) 88
    unicode.caseOrbitVal _ (by rfl)
  iapply (unicode.wp_array_lit_lits 88 unicode.foldPair.ty
    (unicode.caseOrbitTab.map fun p => unicode.fpLit #p.1 #p.2)
    unicode.caseOrbitVal _ (by rfl) (by simp [unicode.caseOrbitVal]) (by rfl) (by decide) ?_)
  · intro j h1 h2 Ψ
    have e1 : unicode.caseOrbitVal[j] =
        unicode.foldPair.mk (unicode.caseOrbitTab[j]'(by simpa using h1)).1
          (unicode.caseOrbitTab[j]'(by simpa using h1)).2 := by
      simp only [unicode.caseOrbitVal, List.getElem_map]
    have h := unicode.wp_fpLit (unicode.caseOrbitTab[j]'(by simpa using h1)).1
      (unicode.caseOrbitTab[j]'(by simpa using h1)).2 Ψ
    rw [← e1] at h
    simp only [List.getElem_map]
    exact h
  isplitr
  · ipureintro
    rfl
  iintro %slO ⟨HslO, -⟩
  iapply wp_fupd
  wp_auto
  ipersist HA
  ipersist HO
  ipersist HslO
  ipersist HR
  ipersist HR_
  ipersist HslR
  ipersist HW
  ipersist HW_
  ipersist «$r0»
  ipersist HslW
  imodintro
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  iframe Hown
  is_pkg_init_finish
  isplitr
  · imodintro; itrivial
  imodintro
  iunfold unicode.isInit
  unfold unicode.asciiFoldVal
  isplitl []
  · iexact HA
  isplitl []
  · iexists _; iframe HO HslO
  isplitl []
  · iexists _; iframe HR HslR
  isplitl []
  · iexists _; iframe HR_ HslR
  · iexists _, _; iframe HW HW_ «$r0» HslW

end proof

end Perennial
