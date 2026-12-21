/-
Shared definitions of the proofs of the Go `unicode` package (`SimpleFold` and what it reads):
its tables, the pure functions its translated functions compute, and its `isPkgInit`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.unicode
public import Perennial.GeneratedProof.unicode

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace unicode

/-! The tables (`tables.go`), as the package's initializer builds them. -/

/-- `asciiFold`: `SimpleFold` of each ASCII rune. -/
def asciiFoldVal : GoArray w16 128 := array.mk 128
  [W16 0, W16 1, W16 2, W16 3, W16 4, W16 5, W16 6, W16 7,
   W16 8, W16 9, W16 10, W16 11, W16 12, W16 13, W16 14, W16 15,
   W16 16, W16 17, W16 18, W16 19, W16 20, W16 21, W16 22, W16 23,
   W16 24, W16 25, W16 26, W16 27, W16 28, W16 29, W16 30, W16 31,
   W16 32, W16 33, W16 34, W16 35, W16 36, W16 37, W16 38, W16 39,
   W16 40, W16 41, W16 42, W16 43, W16 44, W16 45, W16 46, W16 47,
   W16 48, W16 49, W16 50, W16 51, W16 52, W16 53, W16 54, W16 55,
   W16 56, W16 57, W16 58, W16 59, W16 60, W16 61, W16 62, W16 63,
   W16 64, W16 97, W16 98, W16 99, W16 100, W16 101, W16 102, W16 103,
   W16 104, W16 105, W16 106, W16 107, W16 108, W16 109, W16 110, W16 111,
   W16 112, W16 113, W16 114, W16 115, W16 116, W16 117, W16 118, W16 119,
   W16 120, W16 121, W16 122, W16 91, W16 92, W16 93, W16 94, W16 95,
   W16 96, W16 65, W16 66, W16 67, W16 68, W16 69, W16 70, W16 71,
   W16 72, W16 73, W16 74, W16 8490, W16 76, W16 77, W16 78, W16 79,
   W16 80, W16 81, W16 82, W16 383, W16 84, W16 85, W16 86, W16 87,
   W16 88, W16 89, W16 90, W16 123, W16 124, W16 125, W16 126, W16 127]

/-- A `CaseRange` as words: `Lo`, `Hi` and the deltas of `Delta` (upper, lower, title). -/
abbrev CaseRangeT : Type := w32 × w32 × w32 × w32 × w32

/-- `caseOrbit`: `From` and `To` of each entry, the runes whose `SimpleFold` `CaseRanges` does not
give, sorted by `From`. -/
def caseOrbitTab : List (w16 × w16) :=
  [(W16 75, W16 107), (W16 83, W16 115), (W16 107, W16 8490), (W16 115, W16 383),
   (W16 181, W16 924), (W16 197, W16 229), (W16 223, W16 7838), (W16 229, W16 8491),
   (W16 304, W16 304), (W16 305, W16 305), (W16 383, W16 83), (W16 452, W16 453),
   (W16 453, W16 454), (W16 454, W16 452), (W16 455, W16 456), (W16 456, W16 457),
   (W16 457, W16 455), (W16 458, W16 459), (W16 459, W16 460), (W16 460, W16 458),
   (W16 497, W16 498), (W16 498, W16 499), (W16 499, W16 497), (W16 837, W16 921),
   (W16 914, W16 946), (W16 917, W16 949), (W16 920, W16 952), (W16 921, W16 953),
   (W16 922, W16 954), (W16 924, W16 956), (W16 928, W16 960), (W16 929, W16 961),
   (W16 931, W16 962), (W16 934, W16 966), (W16 937, W16 969), (W16 946, W16 976),
   (W16 949, W16 1013), (W16 952, W16 977), (W16 953, W16 8126), (W16 954, W16 1008),
   (W16 956, W16 181), (W16 960, W16 982), (W16 961, W16 1009), (W16 962, W16 963),
   (W16 963, W16 931), (W16 966, W16 981), (W16 969, W16 8486), (W16 976, W16 914),
   (W16 977, W16 1012), (W16 981, W16 934), (W16 982, W16 928), (W16 1008, W16 922),
   (W16 1009, W16 929), (W16 1012, W16 920), (W16 1013, W16 917), (W16 1042, W16 1074),
   (W16 1044, W16 1076), (W16 1054, W16 1086), (W16 1057, W16 1089), (W16 1058, W16 1090),
   (W16 1066, W16 1098), (W16 1074, W16 7296), (W16 1076, W16 7297), (W16 1086, W16 7298),
   (W16 1089, W16 7299), (W16 1090, W16 7300), (W16 1098, W16 7302), (W16 1122, W16 1123),
   (W16 1123, W16 7303), (W16 7296, W16 1042), (W16 7297, W16 1044), (W16 7298, W16 1054),
   (W16 7299, W16 1057), (W16 7300, W16 7301), (W16 7301, W16 1058), (W16 7302, W16 1066),
   (W16 7303, W16 1122), (W16 7304, W16 42570), (W16 7776, W16 7777), (W16 7777, W16 7835),
   (W16 7835, W16 7776), (W16 7838, W16 223), (W16 8126, W16 837), (W16 8486, W16 937),
   (W16 8490, W16 75), (W16 8491, W16 197), (W16 42570, W16 42571), (W16 42571, W16 7304)]

/-- `_CaseRanges` (and `CaseRanges`): the ranges of runes with case mappings, sorted. -/
def caseRangesTab : List CaseRangeT :=
  [(W32 65, W32 90, W32 0, W32 32, W32 0), (W32 97, W32 122, W32 (-32), W32 0, W32 (-32)),
   (W32 181, W32 181, W32 743, W32 0, W32 743), (W32 192, W32 214, W32 0, W32 32, W32 0),
   (W32 216, W32 222, W32 0, W32 32, W32 0), (W32 224, W32 246, W32 (-32), W32 0, W32 (-32)),
   (W32 248, W32 254, W32 (-32), W32 0, W32 (-32)), (W32 255, W32 255, W32 121, W32 0, W32 121),
   (W32 256, W32 303, W32 1114112, W32 1114112, W32 1114112), (W32 304, W32 304, W32 0, W32 (-199), W32 0),
   (W32 305, W32 305, W32 (-232), W32 0, W32 (-232)), (W32 306, W32 311, W32 1114112, W32 1114112, W32 1114112),
   (W32 313, W32 328, W32 1114112, W32 1114112, W32 1114112), (W32 330, W32 375, W32 1114112, W32 1114112, W32 1114112),
   (W32 376, W32 376, W32 0, W32 (-121), W32 0), (W32 377, W32 382, W32 1114112, W32 1114112, W32 1114112),
   (W32 383, W32 383, W32 (-300), W32 0, W32 (-300)), (W32 384, W32 384, W32 195, W32 0, W32 195),
   (W32 385, W32 385, W32 0, W32 210, W32 0), (W32 386, W32 389, W32 1114112, W32 1114112, W32 1114112),
   (W32 390, W32 390, W32 0, W32 206, W32 0), (W32 391, W32 392, W32 1114112, W32 1114112, W32 1114112),
   (W32 393, W32 394, W32 0, W32 205, W32 0), (W32 395, W32 396, W32 1114112, W32 1114112, W32 1114112),
   (W32 398, W32 398, W32 0, W32 79, W32 0), (W32 399, W32 399, W32 0, W32 202, W32 0),
   (W32 400, W32 400, W32 0, W32 203, W32 0), (W32 401, W32 402, W32 1114112, W32 1114112, W32 1114112),
   (W32 403, W32 403, W32 0, W32 205, W32 0), (W32 404, W32 404, W32 0, W32 207, W32 0),
   (W32 405, W32 405, W32 97, W32 0, W32 97), (W32 406, W32 406, W32 0, W32 211, W32 0),
   (W32 407, W32 407, W32 0, W32 209, W32 0), (W32 408, W32 409, W32 1114112, W32 1114112, W32 1114112),
   (W32 410, W32 410, W32 163, W32 0, W32 163), (W32 412, W32 412, W32 0, W32 211, W32 0),
   (W32 413, W32 413, W32 0, W32 213, W32 0), (W32 414, W32 414, W32 130, W32 0, W32 130),
   (W32 415, W32 415, W32 0, W32 214, W32 0), (W32 416, W32 421, W32 1114112, W32 1114112, W32 1114112),
   (W32 422, W32 422, W32 0, W32 218, W32 0), (W32 423, W32 424, W32 1114112, W32 1114112, W32 1114112),
   (W32 425, W32 425, W32 0, W32 218, W32 0), (W32 428, W32 429, W32 1114112, W32 1114112, W32 1114112),
   (W32 430, W32 430, W32 0, W32 218, W32 0), (W32 431, W32 432, W32 1114112, W32 1114112, W32 1114112),
   (W32 433, W32 434, W32 0, W32 217, W32 0), (W32 435, W32 438, W32 1114112, W32 1114112, W32 1114112),
   (W32 439, W32 439, W32 0, W32 219, W32 0), (W32 440, W32 441, W32 1114112, W32 1114112, W32 1114112),
   (W32 444, W32 445, W32 1114112, W32 1114112, W32 1114112), (W32 447, W32 447, W32 56, W32 0, W32 56),
   (W32 452, W32 452, W32 0, W32 2, W32 1), (W32 453, W32 453, W32 (-1), W32 1, W32 0),
   (W32 454, W32 454, W32 (-2), W32 0, W32 (-1)), (W32 455, W32 455, W32 0, W32 2, W32 1),
   (W32 456, W32 456, W32 (-1), W32 1, W32 0), (W32 457, W32 457, W32 (-2), W32 0, W32 (-1)),
   (W32 458, W32 458, W32 0, W32 2, W32 1), (W32 459, W32 459, W32 (-1), W32 1, W32 0),
   (W32 460, W32 460, W32 (-2), W32 0, W32 (-1)), (W32 461, W32 476, W32 1114112, W32 1114112, W32 1114112),
   (W32 477, W32 477, W32 (-79), W32 0, W32 (-79)), (W32 478, W32 495, W32 1114112, W32 1114112, W32 1114112),
   (W32 497, W32 497, W32 0, W32 2, W32 1), (W32 498, W32 498, W32 (-1), W32 1, W32 0),
   (W32 499, W32 499, W32 (-2), W32 0, W32 (-1)), (W32 500, W32 501, W32 1114112, W32 1114112, W32 1114112),
   (W32 502, W32 502, W32 0, W32 (-97), W32 0), (W32 503, W32 503, W32 0, W32 (-56), W32 0),
   (W32 504, W32 543, W32 1114112, W32 1114112, W32 1114112), (W32 544, W32 544, W32 0, W32 (-130), W32 0),
   (W32 546, W32 563, W32 1114112, W32 1114112, W32 1114112), (W32 570, W32 570, W32 0, W32 10795, W32 0),
   (W32 571, W32 572, W32 1114112, W32 1114112, W32 1114112), (W32 573, W32 573, W32 0, W32 (-163), W32 0),
   (W32 574, W32 574, W32 0, W32 10792, W32 0), (W32 575, W32 576, W32 10815, W32 0, W32 10815),
   (W32 577, W32 578, W32 1114112, W32 1114112, W32 1114112), (W32 579, W32 579, W32 0, W32 (-195), W32 0),
   (W32 580, W32 580, W32 0, W32 69, W32 0), (W32 581, W32 581, W32 0, W32 71, W32 0),
   (W32 582, W32 591, W32 1114112, W32 1114112, W32 1114112), (W32 592, W32 592, W32 10783, W32 0, W32 10783),
   (W32 593, W32 593, W32 10780, W32 0, W32 10780), (W32 594, W32 594, W32 10782, W32 0, W32 10782),
   (W32 595, W32 595, W32 (-210), W32 0, W32 (-210)), (W32 596, W32 596, W32 (-206), W32 0, W32 (-206)),
   (W32 598, W32 599, W32 (-205), W32 0, W32 (-205)), (W32 601, W32 601, W32 (-202), W32 0, W32 (-202)),
   (W32 603, W32 603, W32 (-203), W32 0, W32 (-203)), (W32 604, W32 604, W32 42319, W32 0, W32 42319),
   (W32 608, W32 608, W32 (-205), W32 0, W32 (-205)), (W32 609, W32 609, W32 42315, W32 0, W32 42315),
   (W32 611, W32 611, W32 (-207), W32 0, W32 (-207)), (W32 613, W32 613, W32 42280, W32 0, W32 42280),
   (W32 614, W32 614, W32 42308, W32 0, W32 42308), (W32 616, W32 616, W32 (-209), W32 0, W32 (-209)),
   (W32 617, W32 617, W32 (-211), W32 0, W32 (-211)), (W32 618, W32 618, W32 42308, W32 0, W32 42308),
   (W32 619, W32 619, W32 10743, W32 0, W32 10743), (W32 620, W32 620, W32 42305, W32 0, W32 42305),
   (W32 623, W32 623, W32 (-211), W32 0, W32 (-211)), (W32 625, W32 625, W32 10749, W32 0, W32 10749),
   (W32 626, W32 626, W32 (-213), W32 0, W32 (-213)), (W32 629, W32 629, W32 (-214), W32 0, W32 (-214)),
   (W32 637, W32 637, W32 10727, W32 0, W32 10727), (W32 640, W32 640, W32 (-218), W32 0, W32 (-218)),
   (W32 642, W32 642, W32 42307, W32 0, W32 42307), (W32 643, W32 643, W32 (-218), W32 0, W32 (-218)),
   (W32 647, W32 647, W32 42282, W32 0, W32 42282), (W32 648, W32 648, W32 (-218), W32 0, W32 (-218)),
   (W32 649, W32 649, W32 (-69), W32 0, W32 (-69)), (W32 650, W32 651, W32 (-217), W32 0, W32 (-217)),
   (W32 652, W32 652, W32 (-71), W32 0, W32 (-71)), (W32 658, W32 658, W32 (-219), W32 0, W32 (-219)),
   (W32 669, W32 669, W32 42261, W32 0, W32 42261), (W32 670, W32 670, W32 42258, W32 0, W32 42258),
   (W32 837, W32 837, W32 84, W32 0, W32 84), (W32 880, W32 883, W32 1114112, W32 1114112, W32 1114112),
   (W32 886, W32 887, W32 1114112, W32 1114112, W32 1114112), (W32 891, W32 893, W32 130, W32 0, W32 130),
   (W32 895, W32 895, W32 0, W32 116, W32 0), (W32 902, W32 902, W32 0, W32 38, W32 0),
   (W32 904, W32 906, W32 0, W32 37, W32 0), (W32 908, W32 908, W32 0, W32 64, W32 0),
   (W32 910, W32 911, W32 0, W32 63, W32 0), (W32 913, W32 929, W32 0, W32 32, W32 0),
   (W32 931, W32 939, W32 0, W32 32, W32 0), (W32 940, W32 940, W32 (-38), W32 0, W32 (-38)),
   (W32 941, W32 943, W32 (-37), W32 0, W32 (-37)), (W32 945, W32 961, W32 (-32), W32 0, W32 (-32)),
   (W32 962, W32 962, W32 (-31), W32 0, W32 (-31)), (W32 963, W32 971, W32 (-32), W32 0, W32 (-32)),
   (W32 972, W32 972, W32 (-64), W32 0, W32 (-64)), (W32 973, W32 974, W32 (-63), W32 0, W32 (-63)),
   (W32 975, W32 975, W32 0, W32 8, W32 0), (W32 976, W32 976, W32 (-62), W32 0, W32 (-62)),
   (W32 977, W32 977, W32 (-57), W32 0, W32 (-57)), (W32 981, W32 981, W32 (-47), W32 0, W32 (-47)),
   (W32 982, W32 982, W32 (-54), W32 0, W32 (-54)), (W32 983, W32 983, W32 (-8), W32 0, W32 (-8)),
   (W32 984, W32 1007, W32 1114112, W32 1114112, W32 1114112), (W32 1008, W32 1008, W32 (-86), W32 0, W32 (-86)),
   (W32 1009, W32 1009, W32 (-80), W32 0, W32 (-80)), (W32 1010, W32 1010, W32 7, W32 0, W32 7),
   (W32 1011, W32 1011, W32 (-116), W32 0, W32 (-116)), (W32 1012, W32 1012, W32 0, W32 (-60), W32 0),
   (W32 1013, W32 1013, W32 (-96), W32 0, W32 (-96)), (W32 1015, W32 1016, W32 1114112, W32 1114112, W32 1114112),
   (W32 1017, W32 1017, W32 0, W32 (-7), W32 0), (W32 1018, W32 1019, W32 1114112, W32 1114112, W32 1114112),
   (W32 1021, W32 1023, W32 0, W32 (-130), W32 0), (W32 1024, W32 1039, W32 0, W32 80, W32 0),
   (W32 1040, W32 1071, W32 0, W32 32, W32 0), (W32 1072, W32 1103, W32 (-32), W32 0, W32 (-32)),
   (W32 1104, W32 1119, W32 (-80), W32 0, W32 (-80)), (W32 1120, W32 1153, W32 1114112, W32 1114112, W32 1114112),
   (W32 1162, W32 1215, W32 1114112, W32 1114112, W32 1114112), (W32 1216, W32 1216, W32 0, W32 15, W32 0),
   (W32 1217, W32 1230, W32 1114112, W32 1114112, W32 1114112), (W32 1231, W32 1231, W32 (-15), W32 0, W32 (-15)),
   (W32 1232, W32 1327, W32 1114112, W32 1114112, W32 1114112), (W32 1329, W32 1366, W32 0, W32 48, W32 0),
   (W32 1377, W32 1414, W32 (-48), W32 0, W32 (-48)), (W32 4256, W32 4293, W32 0, W32 7264, W32 0),
   (W32 4295, W32 4295, W32 0, W32 7264, W32 0), (W32 4301, W32 4301, W32 0, W32 7264, W32 0),
   (W32 4304, W32 4346, W32 3008, W32 0, W32 0), (W32 4349, W32 4351, W32 3008, W32 0, W32 0),
   (W32 5024, W32 5103, W32 0, W32 38864, W32 0), (W32 5104, W32 5109, W32 0, W32 8, W32 0),
   (W32 5112, W32 5117, W32 (-8), W32 0, W32 (-8)), (W32 7296, W32 7296, W32 (-6254), W32 0, W32 (-6254)),
   (W32 7297, W32 7297, W32 (-6253), W32 0, W32 (-6253)), (W32 7298, W32 7298, W32 (-6244), W32 0, W32 (-6244)),
   (W32 7299, W32 7300, W32 (-6242), W32 0, W32 (-6242)), (W32 7301, W32 7301, W32 (-6243), W32 0, W32 (-6243)),
   (W32 7302, W32 7302, W32 (-6236), W32 0, W32 (-6236)), (W32 7303, W32 7303, W32 (-6181), W32 0, W32 (-6181)),
   (W32 7304, W32 7304, W32 35266, W32 0, W32 35266), (W32 7312, W32 7354, W32 0, W32 (-3008), W32 0),
   (W32 7357, W32 7359, W32 0, W32 (-3008), W32 0), (W32 7545, W32 7545, W32 35332, W32 0, W32 35332),
   (W32 7549, W32 7549, W32 3814, W32 0, W32 3814), (W32 7566, W32 7566, W32 35384, W32 0, W32 35384),
   (W32 7680, W32 7829, W32 1114112, W32 1114112, W32 1114112), (W32 7835, W32 7835, W32 (-59), W32 0, W32 (-59)),
   (W32 7838, W32 7838, W32 0, W32 (-7615), W32 0), (W32 7840, W32 7935, W32 1114112, W32 1114112, W32 1114112),
   (W32 7936, W32 7943, W32 8, W32 0, W32 8), (W32 7944, W32 7951, W32 0, W32 (-8), W32 0),
   (W32 7952, W32 7957, W32 8, W32 0, W32 8), (W32 7960, W32 7965, W32 0, W32 (-8), W32 0),
   (W32 7968, W32 7975, W32 8, W32 0, W32 8), (W32 7976, W32 7983, W32 0, W32 (-8), W32 0),
   (W32 7984, W32 7991, W32 8, W32 0, W32 8), (W32 7992, W32 7999, W32 0, W32 (-8), W32 0),
   (W32 8000, W32 8005, W32 8, W32 0, W32 8), (W32 8008, W32 8013, W32 0, W32 (-8), W32 0),
   (W32 8017, W32 8017, W32 8, W32 0, W32 8), (W32 8019, W32 8019, W32 8, W32 0, W32 8),
   (W32 8021, W32 8021, W32 8, W32 0, W32 8), (W32 8023, W32 8023, W32 8, W32 0, W32 8),
   (W32 8025, W32 8025, W32 0, W32 (-8), W32 0), (W32 8027, W32 8027, W32 0, W32 (-8), W32 0),
   (W32 8029, W32 8029, W32 0, W32 (-8), W32 0), (W32 8031, W32 8031, W32 0, W32 (-8), W32 0),
   (W32 8032, W32 8039, W32 8, W32 0, W32 8), (W32 8040, W32 8047, W32 0, W32 (-8), W32 0),
   (W32 8048, W32 8049, W32 74, W32 0, W32 74), (W32 8050, W32 8053, W32 86, W32 0, W32 86),
   (W32 8054, W32 8055, W32 100, W32 0, W32 100), (W32 8056, W32 8057, W32 128, W32 0, W32 128),
   (W32 8058, W32 8059, W32 112, W32 0, W32 112), (W32 8060, W32 8061, W32 126, W32 0, W32 126),
   (W32 8064, W32 8071, W32 8, W32 0, W32 8), (W32 8072, W32 8079, W32 0, W32 (-8), W32 0),
   (W32 8080, W32 8087, W32 8, W32 0, W32 8), (W32 8088, W32 8095, W32 0, W32 (-8), W32 0),
   (W32 8096, W32 8103, W32 8, W32 0, W32 8), (W32 8104, W32 8111, W32 0, W32 (-8), W32 0),
   (W32 8112, W32 8113, W32 8, W32 0, W32 8), (W32 8115, W32 8115, W32 9, W32 0, W32 9),
   (W32 8120, W32 8121, W32 0, W32 (-8), W32 0), (W32 8122, W32 8123, W32 0, W32 (-74), W32 0),
   (W32 8124, W32 8124, W32 0, W32 (-9), W32 0), (W32 8126, W32 8126, W32 (-7205), W32 0, W32 (-7205)),
   (W32 8131, W32 8131, W32 9, W32 0, W32 9), (W32 8136, W32 8139, W32 0, W32 (-86), W32 0),
   (W32 8140, W32 8140, W32 0, W32 (-9), W32 0), (W32 8144, W32 8145, W32 8, W32 0, W32 8),
   (W32 8152, W32 8153, W32 0, W32 (-8), W32 0), (W32 8154, W32 8155, W32 0, W32 (-100), W32 0),
   (W32 8160, W32 8161, W32 8, W32 0, W32 8), (W32 8165, W32 8165, W32 7, W32 0, W32 7),
   (W32 8168, W32 8169, W32 0, W32 (-8), W32 0), (W32 8170, W32 8171, W32 0, W32 (-112), W32 0),
   (W32 8172, W32 8172, W32 0, W32 (-7), W32 0), (W32 8179, W32 8179, W32 9, W32 0, W32 9),
   (W32 8184, W32 8185, W32 0, W32 (-128), W32 0), (W32 8186, W32 8187, W32 0, W32 (-126), W32 0),
   (W32 8188, W32 8188, W32 0, W32 (-9), W32 0), (W32 8486, W32 8486, W32 0, W32 (-7517), W32 0),
   (W32 8490, W32 8490, W32 0, W32 (-8383), W32 0), (W32 8491, W32 8491, W32 0, W32 (-8262), W32 0),
   (W32 8498, W32 8498, W32 0, W32 28, W32 0), (W32 8526, W32 8526, W32 (-28), W32 0, W32 (-28)),
   (W32 8544, W32 8559, W32 0, W32 16, W32 0), (W32 8560, W32 8575, W32 (-16), W32 0, W32 (-16)),
   (W32 8579, W32 8580, W32 1114112, W32 1114112, W32 1114112), (W32 9398, W32 9423, W32 0, W32 26, W32 0),
   (W32 9424, W32 9449, W32 (-26), W32 0, W32 (-26)), (W32 11264, W32 11311, W32 0, W32 48, W32 0),
   (W32 11312, W32 11359, W32 (-48), W32 0, W32 (-48)), (W32 11360, W32 11361, W32 1114112, W32 1114112, W32 1114112),
   (W32 11362, W32 11362, W32 0, W32 (-10743), W32 0), (W32 11363, W32 11363, W32 0, W32 (-3814), W32 0),
   (W32 11364, W32 11364, W32 0, W32 (-10727), W32 0), (W32 11365, W32 11365, W32 (-10795), W32 0, W32 (-10795)),
   (W32 11366, W32 11366, W32 (-10792), W32 0, W32 (-10792)), (W32 11367, W32 11372, W32 1114112, W32 1114112, W32 1114112),
   (W32 11373, W32 11373, W32 0, W32 (-10780), W32 0), (W32 11374, W32 11374, W32 0, W32 (-10749), W32 0),
   (W32 11375, W32 11375, W32 0, W32 (-10783), W32 0), (W32 11376, W32 11376, W32 0, W32 (-10782), W32 0),
   (W32 11378, W32 11379, W32 1114112, W32 1114112, W32 1114112), (W32 11381, W32 11382, W32 1114112, W32 1114112, W32 1114112),
   (W32 11390, W32 11391, W32 0, W32 (-10815), W32 0), (W32 11392, W32 11491, W32 1114112, W32 1114112, W32 1114112),
   (W32 11499, W32 11502, W32 1114112, W32 1114112, W32 1114112), (W32 11506, W32 11507, W32 1114112, W32 1114112, W32 1114112),
   (W32 11520, W32 11557, W32 (-7264), W32 0, W32 (-7264)), (W32 11559, W32 11559, W32 (-7264), W32 0, W32 (-7264)),
   (W32 11565, W32 11565, W32 (-7264), W32 0, W32 (-7264)), (W32 42560, W32 42605, W32 1114112, W32 1114112, W32 1114112),
   (W32 42624, W32 42651, W32 1114112, W32 1114112, W32 1114112), (W32 42786, W32 42799, W32 1114112, W32 1114112, W32 1114112),
   (W32 42802, W32 42863, W32 1114112, W32 1114112, W32 1114112), (W32 42873, W32 42876, W32 1114112, W32 1114112, W32 1114112),
   (W32 42877, W32 42877, W32 0, W32 (-35332), W32 0), (W32 42878, W32 42887, W32 1114112, W32 1114112, W32 1114112),
   (W32 42891, W32 42892, W32 1114112, W32 1114112, W32 1114112), (W32 42893, W32 42893, W32 0, W32 (-42280), W32 0),
   (W32 42896, W32 42899, W32 1114112, W32 1114112, W32 1114112), (W32 42900, W32 42900, W32 48, W32 0, W32 48),
   (W32 42902, W32 42921, W32 1114112, W32 1114112, W32 1114112), (W32 42922, W32 42922, W32 0, W32 (-42308), W32 0),
   (W32 42923, W32 42923, W32 0, W32 (-42319), W32 0), (W32 42924, W32 42924, W32 0, W32 (-42315), W32 0),
   (W32 42925, W32 42925, W32 0, W32 (-42305), W32 0), (W32 42926, W32 42926, W32 0, W32 (-42308), W32 0),
   (W32 42928, W32 42928, W32 0, W32 (-42258), W32 0), (W32 42929, W32 42929, W32 0, W32 (-42282), W32 0),
   (W32 42930, W32 42930, W32 0, W32 (-42261), W32 0), (W32 42931, W32 42931, W32 0, W32 928, W32 0),
   (W32 42932, W32 42947, W32 1114112, W32 1114112, W32 1114112), (W32 42948, W32 42948, W32 0, W32 (-48), W32 0),
   (W32 42949, W32 42949, W32 0, W32 (-42307), W32 0), (W32 42950, W32 42950, W32 0, W32 (-35384), W32 0),
   (W32 42951, W32 42954, W32 1114112, W32 1114112, W32 1114112), (W32 42960, W32 42961, W32 1114112, W32 1114112, W32 1114112),
   (W32 42966, W32 42969, W32 1114112, W32 1114112, W32 1114112), (W32 42997, W32 42998, W32 1114112, W32 1114112, W32 1114112),
   (W32 43859, W32 43859, W32 (-928), W32 0, W32 (-928)), (W32 43888, W32 43967, W32 (-38864), W32 0, W32 (-38864)),
   (W32 65313, W32 65338, W32 0, W32 32, W32 0), (W32 65345, W32 65370, W32 (-32), W32 0, W32 (-32)),
   (W32 66560, W32 66599, W32 0, W32 40, W32 0), (W32 66600, W32 66639, W32 (-40), W32 0, W32 (-40)),
   (W32 66736, W32 66771, W32 0, W32 40, W32 0), (W32 66776, W32 66811, W32 (-40), W32 0, W32 (-40)),
   (W32 66928, W32 66938, W32 0, W32 39, W32 0), (W32 66940, W32 66954, W32 0, W32 39, W32 0),
   (W32 66956, W32 66962, W32 0, W32 39, W32 0), (W32 66964, W32 66965, W32 0, W32 39, W32 0),
   (W32 66967, W32 66977, W32 (-39), W32 0, W32 (-39)), (W32 66979, W32 66993, W32 (-39), W32 0, W32 (-39)),
   (W32 66995, W32 67001, W32 (-39), W32 0, W32 (-39)), (W32 67003, W32 67004, W32 (-39), W32 0, W32 (-39)),
   (W32 68736, W32 68786, W32 0, W32 64, W32 0), (W32 68800, W32 68850, W32 (-64), W32 0, W32 (-64)),
   (W32 71840, W32 71871, W32 0, W32 32, W32 0), (W32 71872, W32 71903, W32 (-32), W32 0, W32 (-32)),
   (W32 93760, W32 93791, W32 0, W32 32, W32 0), (W32 93792, W32 93823, W32 (-32), W32 0, W32 (-32)),
   (W32 125184, W32 125217, W32 0, W32 34, W32 0), (W32 125218, W32 125251, W32 (-34), W32 0, W32 (-34))]

section defs
variable [GooseExts]

/-- A `CaseRangeT` as the Go struct. -/
def CaseRange.ofT (t : CaseRangeT) : CaseRange :=
  CaseRange.mk t.1 t.2.1 (array.mk 3 [t.2.2.1, t.2.2.2.1, t.2.2.2.2])

/-- A `CaseRange` as words. -/
def CaseRange.toT (cr : CaseRange) : CaseRangeT :=
  (cr.Lo', cr.Hi', cr.Delta'.arr.getD 0 (W32 0), cr.Delta'.arr.getD 1 (W32 0),
    cr.Delta'.arr.getD 2 (W32 0))

def caseOrbitVal : List foldPair := caseOrbitTab.map (fun p => foldPair.mk p.1 p.2)

def caseRangesVal : List CaseRange := caseRangesTab.map CaseRange.ofT

end defs

/-! The pure functions. -/

/-- Whether the case range `t` contains `r` (`rune(cr.Lo) <= r && r <= rune(cr.Hi)`). -/
def inCaseRange (r : w32) (t : CaseRangeT) : Bool :=
  decide (sint.Z t.1 ≤ sint.Z r ∧ sint.Z r ≤ sint.Z t.2.1)

/-- The delta of case `c` (`UpperCase`, `LowerCase` or `TitleCase`) of a case range. -/
def CaseRangeT.delta (t : CaseRangeT) (c : w64) : w32 :=
  if sint.Z c = 0 then t.2.2.1 else if sint.Z c = 1 then t.2.2.2.1 else t.2.2.2.2

/-- `convertCase(c, r, cr)`: `r` mapped to case `c` by the range `t` that contains it: `r` plus
the range's delta for `c`, or, in an upper-lower sequence (delta `UpperLower`, above `MaxRune`),
the even (upper) or odd (lower and title) rune of `r`'s pair. -/
def convertCaseOf (c : w64) (r : w32) (t : CaseRangeT) : w32 :=
  if 1114111 < sint.Z (t.delta c) then
    t.1 + (((r - t.1) &&& ~~~(W32 1)) ||| W32 (sint.Z (c &&& W64 1)))
  else r + t.delta c

/-- `SimpleFold(r)`: the next rune after `r` in its orbit under Unicode simple case folding (the
smallest rune above `r` that folds to the same, else the smallest one), as Go's tables give it;
`r` itself for a rune with no other case, or not a valid code point. -/
def simpleFoldOf (r : w32) : w32 :=
  if sint.Z r < 0 ∨ 1114111 < sint.Z r then r
  else if sint.Z r < 128 then W32 (uint.Z (asciiFoldVal.arr.getD (sint.nat r) (W16 0)))
  else match caseOrbitTab.find? (fun p => decide (uint.Z p.1 = sint.Z r)) with
  | some p => W32 (uint.Z p.2)
  | none =>
    match caseRangesTab.find? (inCaseRange r) with
    | some t =>
      if convertCaseOf (W64 1) r t ≠ r then convertCaseOf (W64 1) r t
      else convertCaseOf (W64 0) r t
    | none => r

/-! `IsSpace` and its table. -/

/-- `_White_Space`'s `R16` (`tables.go`), as `(Lo, Hi, Stride)`; its `R32` is empty and its
`LatinOffset` is 2. -/
def whiteSpaceTab : List (w16 × w16 × w16) :=
  [(W16 0x0009, W16 0x000d, W16 1), (W16 0x0020, W16 0x0085, W16 101),
   (W16 0x00a0, W16 0x1680, W16 5600), (W16 0x2000, W16 0x200a, W16 1),
   (W16 0x2028, W16 0x2029, W16 1), (W16 0x202f, W16 0x205f, W16 48),
   (W16 0x3000, W16 0x3000, W16 1)]

section defs16
variable [GooseExts]

/-- `_White_Space`'s `R16`, as the Go structs. -/
def whiteSpaceVal : List Range16 := whiteSpaceTab.map (fun t => Range16.mk t.1 t.2.1 t.2.2)

/-- `is16(ranges, r)`'s linear search (`letter.go`): the first range whose `Hi` is at least `r`
decides, `false` if `r` is below its `Lo`, else whether `r` is on its stride. -/
def lin16 : List Range16 → w16 → Bool
  | [], _ => false
  | rg :: rs, r =>
    if uint.Z r < uint.Z rg.Lo' then false
    else if uint.Z r ≤ uint.Z rg.Hi' then
      decide (rg.Stride' = W16 1) || decide ((r - rg.Lo') % rg.Stride' = W16 0)
    else lin16 rs r

/-- `isExcludingLatin(tab, r)` for a table with `R16` `rs`, an empty `R32` and `LatinOffset`
`off` (`letter.go`): the linear search of `rs[off:]` if `r` is at most the last range's `Hi`. -/
def exclLatin16 (rs : List Range16) (off : Nat) (r : w32) : Bool :=
  if off < rs.length ∧ uint.Z r ≤ uint.Z (rs.getLastD (Range16.mk (W16 0) (W16 0) (W16 0))).Hi' then
    lin16 (rs.drop off) (W16 (uint.Z r))
  else false

end defs16

/-- `IsSpace(r)`: whether `r` has the Unicode property White_Space (Unicode 15.0, `tables.go`'s
`White_Space` with the Latin-1 ones `graphic.go` lists: `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`,
`' '`, U+0085 (NEL), U+00A0 (NBSP)); a negative `r` is none. -/
def isSpace (r : w32) : Bool :=
  decide (let n := uint.Z r
    (9 ≤ n ∧ n ≤ 13) ∨ n = 0x20 ∨ n = 0x85 ∨ n = 0xA0 ∨ n = 0x1680 ∨
      (0x2000 ≤ n ∧ n ≤ 0x200A) ∨ n = 0x2028 ∨ n = 0x2029 ∨ n = 0x202F ∨ n = 0x205F ∨
      n = 0x3000)

section facts16
variable [GooseExts]

/-- One range of `lin16`, in numbers. -/
theorem lin16_cons (lo hi st : w16) (rs : List Range16) (r : w16) (hst : st ≠ W16 0) :
    lin16 (Range16.mk lo hi st :: rs) r =
      if r.toNat < lo.toNat then false
      else if r.toNat ≤ hi.toNat then
        decide (st.toNat = 1 ∨ (r.toNat - lo.toNat) % st.toNat = 0)
      else lin16 rs r := by
  have hs : st.toNat ≠ 0 := fun h => hst (by word)
  simp only [lin16, uint.Z]
  by_cases h1 : r.toNat < lo.toNat
  · simp [h1]
  · by_cases h2 : r.toNat ≤ hi.toNat
    · have hm : ((r - lo) % st).toNat = (r.toNat - lo.toNat) % st.toNat := by
        rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; omega)]
      have e1 : (st = W16 1) ↔ st.toNat = 1 := by
        constructor <;> intro h
        · rw [h]; rfl
        · exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
      have e2 : ((r - lo) % st = W16 0) ↔ (r.toNat - lo.toNat) % st.toNat = 0 := by
        rw [← hm]
        constructor <;> intro h
        · rw [h]; rfl
        · exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
      simp only [show ¬ ((r.toNat : Int) < (lo.toNat : Int)) by omega,
        show (r.toNat : Int) ≤ (hi.toNat : Int) by omega, ↓reduceIte, h1, h2]
      simp only [Bool.decide_or, e1, e2]
    · simp only [show ¬ ((r.toNat : Int) < (lo.toNat : Int)) by omega,
        show ¬ ((r.toNat : Int) ≤ (hi.toNat : Int)) by omega, ↓reduceIte, h1, h2]

theorem w32_eq_lit (r : w32) (k : Int) (hk : 0 ≤ k ∧ k < 2 ^ 32) : r = W32 k ↔ uint.Z r = k := by
  constructor
  · intro h; subst h; word
  · intro h; word

/-- Above Latin-1, `isExcludingLatin(White_Space, r)` is `isSpace r`. -/
theorem whiteSpace_exclLatin (r : w32) (h : 255 < uint.Z r) :
    exclLatin16 whiteSpaceVal 2 r = isSpace r := by
  have hr : uint.Z r < 2 ^ 32 := by simp only [uint.Z]; omega
  unfold exclLatin16 isSpace
  have hlast : uint.Z (whiteSpaceVal.getLastD (Range16.mk (W16 0) (W16 0) (W16 0))).Hi' = 12288 := by
    rfl
  rw [hlast]
  by_cases hle : uint.Z r ≤ 12288
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (show 2 < whiteSpaceVal.length ∧ uint.Z r ≤ 12288 from
      ⟨by simp [whiteSpaceVal, whiteSpaceTab], hle⟩))]
    have h16 : (W16 (uint.Z r)).toNat = (uint.Z r).toNat := by
      simp only [uint.Z] at hle ⊢; word
    simp only [whiteSpaceVal, whiteSpaceTab, List.map_cons, List.map_nil, List.drop_succ_cons,
      List.drop_zero]
    rw [lin16_cons _ _ _ _ _ (by decide), lin16_cons _ _ _ _ _ (by decide),
      lin16_cons _ _ _ _ _ (by decide), lin16_cons _ _ _ _ _ (by decide),
      lin16_cons _ _ _ _ _ (by decide)]
    simp only [lin16, h16, show (W16 0x00a0).toNat = 160 from rfl,
      show (W16 0x1680).toNat = 5760 from rfl, show (W16 5600).toNat = 5600 from rfl,
      show (W16 0x2000).toNat = 8192 from rfl, show (W16 0x200a).toNat = 8202 from rfl,
      show (W16 1).toNat = 1 from rfl, show (W16 0x2028).toNat = 8232 from rfl,
      show (W16 0x2029).toNat = 8233 from rfl, show (W16 0x202f).toNat = 8239 from rfl,
      show (W16 0x205f).toNat = 8287 from rfl, show (W16 48).toNat = 48 from rfl,
      show (W16 0x3000).toNat = 12288 from rfl]
    have h0 : 0 ≤ uint.Z r := by simp only [uint.Z]; omega
    repeat' split
    all_goals simp only [decide_eq_decide, Bool.false_eq, decide_eq_false_iff_not]
    all_goals omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (2 < whiteSpaceVal.length ∧ uint.Z r ≤ 12288) by omega))]
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    omega

/-- In Latin-1, `isSpace r` is `IsSpace`'s switch. -/
theorem isSpace_latin1 (r : w32) (h : uint.Z r ≤ 255) :
    isSpace r = decide (r = W32 160 ∨ r = W32 133 ∨ r = W32 32 ∨ r = W32 13 ∨ r = W32 12 ∨
      r = W32 11 ∨ r = W32 10 ∨ r = W32 9) := by
  unfold isSpace
  simp only [decide_eq_decide]
  rw [w32_eq_lit r 160 (by omega), w32_eq_lit r 133 (by omega), w32_eq_lit r 32 (by omega),
    w32_eq_lit r 13 (by omega), w32_eq_lit r 12 (by omega), w32_eq_lit r 11 (by omega),
    w32_eq_lit r 10 (by omega), w32_eq_lit r 9 (by omega)]
  omega

end facts16

section sorted
variable [GooseExts]

/-- A list of case ranges that `lookupCaseRange`'s binary search can search: each range is not
empty, and they are sorted and disjoint. -/
def caseRangesSorted (xs : List CaseRange) : Prop :=
  (∀ cr ∈ xs, sint.Z cr.Lo' ≤ sint.Z cr.Hi') ∧
    xs.Pairwise (fun a b => sint.Z a.Hi' < sint.Z b.Lo')

end sorted

/-! Facts about the tables. -/

theorem caseRangesTab_length : caseRangesTab.length = 328 := by decide +kernel
theorem caseOrbitTab_length : caseOrbitTab.length = 88 := by decide +kernel

theorem caseRangesTab_nonempty : ∀ t ∈ caseRangesTab, sint.Z t.1 ≤ sint.Z t.2.1 := by
  decide +kernel

theorem caseRangesTab_sorted :
    caseRangesTab.Pairwise (fun a b => sint.Z a.2.1 < sint.Z b.1) := by
  decide +kernel

/-- `caseOrbit` is sorted by `From`, strictly. -/
theorem caseOrbitTab_sorted :
    caseOrbitTab.Pairwise (fun a b => uint.Z a.1 < uint.Z b.1) := by
  decide +kernel

theorem shiftr_1_eq_div (x : w64) : x >>> W64 1 = x / (2 : w64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.ushiftRight_eq', show (W64 1).toNat = 1 from rfl, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
  rfl

section facts
variable [GooseExts]

theorem caseRangesVal_sorted : caseRangesSorted caseRangesVal := by
  unfold caseRangesSorted caseRangesVal
  refine ⟨?_, ?_⟩
  · intro cr hcr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hcr
    exact caseRangesTab_nonempty t ht
  · exact List.pairwise_map.2 caseRangesTab_sorted

theorem CaseRange.toT_ofT (t : CaseRangeT) : (CaseRange.ofT t).toT = t := rfl

theorem caseRangesVal_find? (r : w32) :
    caseRangesVal.find? (fun cr => inCaseRange r cr.toT) =
      (caseRangesTab.find? (inCaseRange r)).map CaseRange.ofT := by
  unfold caseRangesVal
  rw [List.find?_map]
  rfl

theorem caseOrbitVal_getElem (i : Nat) (h : i < caseOrbitVal.length) :
    caseOrbitVal[i] = foldPair.mk (caseOrbitTab[i]'(by simpa [caseOrbitVal] using h)).1
      (caseOrbitTab[i]'(by simpa [caseOrbitVal] using h)).2 := by
  simp [caseOrbitVal]

theorem caseOrbitVal_length' : caseOrbitVal.length = 88 := by
  simp [caseOrbitVal, caseOrbitTab_length]

end facts

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

/-- The package-initialized state (persistent: the package never writes its tables after
initialization, and its clients get no write permission): `asciiFold`, `caseOrbit`,
`CaseRanges` and `_CaseRanges` hold the tables, and `White_Space` and `_White_Space` the same
pointer to `_White_Space`'s `RangeTable`. -/
abbrev isInit : IProp GF :=
  iprop(globalAddr asciiFold ↦□ asciiFoldVal ∗
    (∃ sl : GoSlice, globalAddr caseOrbit ↦□ sl ∗ sl ↦*□ caseOrbitVal) ∗
    (∃ sl : GoSlice, globalAddr CaseRanges ↦□ sl ∗ sl ↦*□ caseRangesVal) ∗
    (∃ sl : GoSlice, globalAddr _CaseRanges ↦□ sl ∗ sl ↦*□ caseRangesVal) ∗
    (∃ (p : Loc) (sl : GoSlice), globalAddr White_Space ↦□ p ∗ globalAddr _White_Space ↦□ p ∗
      p ↦□ RangeTable.mk sl slice.nil (W64 2) ∗ sl ↦*□ whiteSpaceVal))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.unicode :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.unicode :=
  build_get_is_pkg_init_wf

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.unicode ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.unicode

end init

end unicode

end Perennial
