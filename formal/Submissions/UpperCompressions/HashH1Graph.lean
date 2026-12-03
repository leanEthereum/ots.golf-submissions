import Submissions.UpperCompressions.HashH1Path
import Submissions.UpperCompressions.ProofBundle00

/-!
# Global shared-DAG research geometry

One block has 42 length-24 chains and 377 hash nodes under three tops.
Binary and unary inputs are padded by repeating an existing input.
The private value has only one consuming hash node.
-/

open scoped BigOperators

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

namespace OptimalOTS.WeightedConstruction.LongChain91

/-! ## Block structure -/

/-- An input of a block hash node: the top of a chain or another hash value. -/
inductive Kid where
  | c (k : Fin 42)
  | h (j : Fin 377)
  deriving DecidableEq, Fintype

/-- Forty-two length-24 chains and the searched ternary DAG.
Slot `2` holds the exclusive kid of each hash node. -/
def kid : Fin 377 → Fin 3 → Kid := (fun tableIndex : Fin 377 => (if tableIndex.val < 188 then (if tableIndex.val < 94 then (if tableIndex.val < 47 then (if tableIndex.val < 23 then (if tableIndex.val < 11 then (if tableIndex.val < 5 then (if tableIndex.val < 2 then (if tableIndex.val < 1 then ![.c 41, .c 40, .c 40] else ![.h 0, .c 41, .c 39]) else (if tableIndex.val < 3 then ![.c 41, .c 38, .c 38] else (if tableIndex.val < 4 then ![.h 1, .h 0, .h 2] else ![.h 0, .c 41, .c 37]))) else (if tableIndex.val < 8 then (if tableIndex.val < 6 then ![.h 3, .h 1, .h 4] else (if tableIndex.val < 7 then ![.c 41, .c 36, .c 36] else ![.h 1, .h 0, .h 6])) else (if tableIndex.val < 9 then ![.h 5, .h 3, .h 7] else (if tableIndex.val < 10 then ![.h 0, .c 41, .c 35] else ![.h 3, .h 1, .h 9])))) else (if tableIndex.val < 17 then (if tableIndex.val < 14 then (if tableIndex.val < 12 then ![.h 8, .h 5, .h 10] else (if tableIndex.val < 13 then ![.c 41, .c 34, .c 34] else ![.h 1, .h 0, .h 12])) else (if tableIndex.val < 15 then ![.h 5, .h 3, .h 13] else (if tableIndex.val < 16 then ![.h 11, .h 8, .h 14] else ![.h 0, .c 41, .c 33]))) else (if tableIndex.val < 20 then (if tableIndex.val < 18 then ![.h 3, .h 1, .h 16] else (if tableIndex.val < 19 then ![.h 8, .h 5, .h 17] else ![.h 15, .h 11, .h 18])) else (if tableIndex.val < 21 then ![.c 41, .c 32, .c 32] else (if tableIndex.val < 22 then ![.h 1, .h 0, .h 20] else ![.h 5, .h 3, .h 21]))))) else (if tableIndex.val < 35 then (if tableIndex.val < 29 then (if tableIndex.val < 26 then (if tableIndex.val < 24 then ![.h 11, .h 8, .h 22] else (if tableIndex.val < 25 then ![.h 19, .h 15, .h 23] else ![.h 0, .c 41, .c 31])) else (if tableIndex.val < 27 then ![.h 3, .h 1, .h 25] else (if tableIndex.val < 28 then ![.h 8, .h 5, .h 26] else ![.h 15, .h 11, .h 27]))) else (if tableIndex.val < 32 then (if tableIndex.val < 30 then ![.h 24, .h 19, .h 28] else (if tableIndex.val < 31 then ![.c 41, .c 30, .c 30] else ![.h 1, .h 0, .h 30])) else (if tableIndex.val < 33 then ![.h 5, .h 3, .h 31] else (if tableIndex.val < 34 then ![.h 11, .h 8, .h 32] else ![.h 19, .h 15, .h 33])))) else (if tableIndex.val < 41 then (if tableIndex.val < 38 then (if tableIndex.val < 36 then ![.h 29, .h 24, .h 34] else (if tableIndex.val < 37 then ![.h 0, .c 41, .c 29] else ![.h 3, .h 1, .h 36])) else (if tableIndex.val < 39 then ![.h 8, .h 5, .h 37] else (if tableIndex.val < 40 then ![.h 15, .h 11, .h 38] else ![.h 24, .h 19, .h 39]))) else (if tableIndex.val < 44 then (if tableIndex.val < 42 then ![.h 35, .h 29, .h 40] else (if tableIndex.val < 43 then ![.c 41, .c 28, .c 28] else ![.h 1, .h 0, .h 42])) else (if tableIndex.val < 45 then ![.h 5, .h 3, .h 43] else (if tableIndex.val < 46 then ![.h 11, .h 8, .h 44] else ![.h 19, .h 15, .h 45])))))) else (if tableIndex.val < 70 then (if tableIndex.val < 58 then (if tableIndex.val < 52 then (if tableIndex.val < 49 then (if tableIndex.val < 48 then ![.h 29, .h 24, .h 46] else ![.h 41, .h 35, .h 47]) else (if tableIndex.val < 50 then ![.h 0, .c 41, .c 27] else (if tableIndex.val < 51 then ![.h 3, .h 1, .h 49] else ![.h 8, .h 5, .h 50]))) else (if tableIndex.val < 55 then (if tableIndex.val < 53 then ![.h 15, .h 11, .h 51] else (if tableIndex.val < 54 then ![.h 24, .h 19, .h 52] else ![.h 35, .h 29, .h 53])) else (if tableIndex.val < 56 then ![.h 48, .h 41, .h 54] else (if tableIndex.val < 57 then ![.c 41, .c 26, .c 26] else ![.h 1, .h 0, .h 56])))) else (if tableIndex.val < 64 then (if tableIndex.val < 61 then (if tableIndex.val < 59 then ![.h 5, .h 3, .h 57] else (if tableIndex.val < 60 then ![.h 11, .h 8, .h 58] else ![.h 19, .h 15, .h 59])) else (if tableIndex.val < 62 then ![.h 29, .h 24, .h 60] else (if tableIndex.val < 63 then ![.h 41, .h 35, .h 61] else ![.h 55, .h 48, .h 62]))) else (if tableIndex.val < 67 then (if tableIndex.val < 65 then ![.h 0, .c 41, .c 25] else (if tableIndex.val < 66 then ![.h 3, .h 1, .h 64] else ![.h 8, .h 5, .h 65])) else (if tableIndex.val < 68 then ![.h 15, .h 11, .h 66] else (if tableIndex.val < 69 then ![.h 24, .h 19, .h 67] else ![.h 35, .h 29, .h 68]))))) else (if tableIndex.val < 82 then (if tableIndex.val < 76 then (if tableIndex.val < 73 then (if tableIndex.val < 71 then ![.h 48, .h 41, .h 69] else (if tableIndex.val < 72 then ![.h 63, .h 55, .h 70] else ![.c 41, .c 24, .c 24])) else (if tableIndex.val < 74 then ![.h 1, .h 0, .h 72] else (if tableIndex.val < 75 then ![.h 5, .h 3, .h 73] else ![.h 11, .h 8, .h 74]))) else (if tableIndex.val < 79 then (if tableIndex.val < 77 then ![.h 19, .h 15, .h 75] else (if tableIndex.val < 78 then ![.h 29, .h 24, .h 76] else ![.h 41, .h 35, .h 77])) else (if tableIndex.val < 80 then ![.h 55, .h 48, .h 78] else (if tableIndex.val < 81 then ![.h 71, .h 63, .h 79] else ![.h 0, .c 41, .c 23])))) else (if tableIndex.val < 88 then (if tableIndex.val < 85 then (if tableIndex.val < 83 then ![.h 3, .h 1, .h 81] else (if tableIndex.val < 84 then ![.h 8, .h 5, .h 82] else ![.h 15, .h 11, .h 83])) else (if tableIndex.val < 86 then ![.h 24, .h 19, .h 84] else (if tableIndex.val < 87 then ![.h 35, .h 29, .h 85] else ![.h 48, .h 41, .h 86]))) else (if tableIndex.val < 91 then (if tableIndex.val < 89 then ![.h 63, .h 55, .h 87] else (if tableIndex.val < 90 then ![.h 80, .h 71, .h 88] else ![.c 41, .c 22, .c 22])) else (if tableIndex.val < 92 then ![.h 1, .h 0, .h 90] else (if tableIndex.val < 93 then ![.h 5, .h 3, .h 91] else ![.h 11, .h 8, .h 92]))))))) else (if tableIndex.val < 141 then (if tableIndex.val < 117 then (if tableIndex.val < 105 then (if tableIndex.val < 99 then (if tableIndex.val < 96 then (if tableIndex.val < 95 then ![.h 19, .h 15, .h 93] else ![.h 29, .h 24, .h 94]) else (if tableIndex.val < 97 then ![.h 41, .h 35, .h 95] else (if tableIndex.val < 98 then ![.h 55, .h 48, .h 96] else ![.h 71, .h 63, .h 97]))) else (if tableIndex.val < 102 then (if tableIndex.val < 100 then ![.h 89, .h 80, .h 98] else (if tableIndex.val < 101 then ![.h 0, .c 41, .c 21] else ![.h 3, .h 1, .h 100])) else (if tableIndex.val < 103 then ![.h 8, .h 5, .h 101] else (if tableIndex.val < 104 then ![.h 15, .h 11, .h 102] else ![.h 24, .h 19, .h 103])))) else (if tableIndex.val < 111 then (if tableIndex.val < 108 then (if tableIndex.val < 106 then ![.h 35, .h 29, .h 104] else (if tableIndex.val < 107 then ![.h 48, .h 41, .h 105] else ![.h 63, .h 55, .h 106])) else (if tableIndex.val < 109 then ![.h 80, .h 71, .h 107] else (if tableIndex.val < 110 then ![.h 99, .h 89, .h 108] else ![.c 41, .c 20, .c 20]))) else (if tableIndex.val < 114 then (if tableIndex.val < 112 then ![.h 1, .h 0, .h 110] else (if tableIndex.val < 113 then ![.h 5, .h 3, .h 111] else ![.h 11, .h 8, .h 112])) else (if tableIndex.val < 115 then ![.h 19, .h 15, .h 113] else (if tableIndex.val < 116 then ![.h 29, .h 24, .h 114] else ![.h 41, .h 35, .h 115]))))) else (if tableIndex.val < 129 then (if tableIndex.val < 123 then (if tableIndex.val < 120 then (if tableIndex.val < 118 then ![.h 55, .h 48, .h 116] else (if tableIndex.val < 119 then ![.h 71, .h 63, .h 117] else ![.h 89, .h 80, .h 118])) else (if tableIndex.val < 121 then ![.h 109, .h 99, .h 119] else (if tableIndex.val < 122 then ![.h 0, .c 41, .c 19] else ![.h 3, .h 1, .h 121]))) else (if tableIndex.val < 126 then (if tableIndex.val < 124 then ![.h 8, .h 5, .h 122] else (if tableIndex.val < 125 then ![.h 15, .h 11, .h 123] else ![.h 24, .h 19, .h 124])) else (if tableIndex.val < 127 then ![.h 35, .h 29, .h 125] else (if tableIndex.val < 128 then ![.h 48, .h 41, .h 126] else ![.h 63, .h 55, .h 127])))) else (if tableIndex.val < 135 then (if tableIndex.val < 132 then (if tableIndex.val < 130 then ![.h 80, .h 71, .h 128] else (if tableIndex.val < 131 then ![.h 99, .h 89, .h 129] else ![.h 120, .h 109, .h 130])) else (if tableIndex.val < 133 then ![.c 41, .c 18, .c 18] else (if tableIndex.val < 134 then ![.h 1, .h 0, .h 132] else ![.h 5, .h 3, .h 133]))) else (if tableIndex.val < 138 then (if tableIndex.val < 136 then ![.h 11, .h 8, .h 134] else (if tableIndex.val < 137 then ![.h 19, .h 15, .h 135] else ![.h 29, .h 24, .h 136])) else (if tableIndex.val < 139 then ![.h 41, .h 35, .h 137] else (if tableIndex.val < 140 then ![.h 55, .h 48, .h 138] else ![.h 71, .h 63, .h 139])))))) else (if tableIndex.val < 164 then (if tableIndex.val < 152 then (if tableIndex.val < 146 then (if tableIndex.val < 143 then (if tableIndex.val < 142 then ![.h 89, .h 80, .h 140] else ![.h 109, .h 99, .h 141]) else (if tableIndex.val < 144 then ![.h 131, .h 120, .h 142] else (if tableIndex.val < 145 then ![.h 0, .c 41, .c 17] else ![.h 3, .h 1, .h 144]))) else (if tableIndex.val < 149 then (if tableIndex.val < 147 then ![.h 8, .h 5, .h 145] else (if tableIndex.val < 148 then ![.h 15, .h 11, .h 146] else ![.h 24, .h 19, .h 147])) else (if tableIndex.val < 150 then ![.h 35, .h 29, .h 148] else (if tableIndex.val < 151 then ![.h 48, .h 41, .h 149] else ![.h 63, .h 55, .h 150])))) else (if tableIndex.val < 158 then (if tableIndex.val < 155 then (if tableIndex.val < 153 then ![.h 80, .h 71, .h 151] else (if tableIndex.val < 154 then ![.h 99, .h 89, .h 152] else ![.h 120, .h 109, .h 153])) else (if tableIndex.val < 156 then ![.h 143, .h 131, .h 154] else (if tableIndex.val < 157 then ![.c 41, .c 16, .c 16] else ![.h 1, .h 0, .h 156]))) else (if tableIndex.val < 161 then (if tableIndex.val < 159 then ![.h 5, .h 3, .h 157] else (if tableIndex.val < 160 then ![.h 11, .h 8, .h 158] else ![.h 19, .h 15, .h 159])) else (if tableIndex.val < 162 then ![.h 29, .h 24, .h 160] else (if tableIndex.val < 163 then ![.h 41, .h 35, .h 161] else ![.h 55, .h 48, .h 162]))))) else (if tableIndex.val < 176 then (if tableIndex.val < 170 then (if tableIndex.val < 167 then (if tableIndex.val < 165 then ![.h 71, .h 63, .h 163] else (if tableIndex.val < 166 then ![.h 89, .h 80, .h 164] else ![.h 109, .h 99, .h 165])) else (if tableIndex.val < 168 then ![.h 131, .h 120, .h 166] else (if tableIndex.val < 169 then ![.h 155, .h 143, .h 167] else ![.h 0, .c 41, .c 15]))) else (if tableIndex.val < 173 then (if tableIndex.val < 171 then ![.h 3, .h 1, .h 169] else (if tableIndex.val < 172 then ![.h 8, .h 5, .h 170] else ![.h 15, .h 11, .h 171])) else (if tableIndex.val < 174 then ![.h 24, .h 19, .h 172] else (if tableIndex.val < 175 then ![.h 35, .h 29, .h 173] else ![.h 48, .h 41, .h 174])))) else (if tableIndex.val < 182 then (if tableIndex.val < 179 then (if tableIndex.val < 177 then ![.h 63, .h 55, .h 175] else (if tableIndex.val < 178 then ![.h 80, .h 71, .h 176] else ![.h 99, .h 89, .h 177])) else (if tableIndex.val < 180 then ![.h 120, .h 109, .h 178] else (if tableIndex.val < 181 then ![.h 143, .h 131, .h 179] else ![.h 168, .h 155, .h 180]))) else (if tableIndex.val < 185 then (if tableIndex.val < 183 then ![.h 1, .h 0, .c 14] else (if tableIndex.val < 184 then ![.h 5, .h 3, .h 182] else ![.h 11, .h 8, .h 183])) else (if tableIndex.val < 186 then ![.h 19, .h 15, .h 184] else (if tableIndex.val < 187 then ![.h 29, .h 24, .h 185] else ![.h 41, .h 35, .h 186])))))))) else (if tableIndex.val < 282 then (if tableIndex.val < 235 then (if tableIndex.val < 211 then (if tableIndex.val < 199 then (if tableIndex.val < 193 then (if tableIndex.val < 190 then (if tableIndex.val < 189 then ![.h 55, .h 48, .h 187] else ![.h 71, .h 63, .h 188]) else (if tableIndex.val < 191 then ![.h 89, .h 80, .h 189] else (if tableIndex.val < 192 then ![.h 109, .h 99, .h 190] else ![.h 131, .h 120, .h 191]))) else (if tableIndex.val < 196 then (if tableIndex.val < 194 then ![.h 155, .h 143, .h 192] else (if tableIndex.val < 195 then ![.h 181, .h 168, .h 193] else ![.h 3, .h 1, .c 13])) else (if tableIndex.val < 197 then ![.h 8, .h 5, .h 195] else (if tableIndex.val < 198 then ![.h 15, .h 11, .h 196] else ![.h 24, .h 19, .h 197])))) else (if tableIndex.val < 205 then (if tableIndex.val < 202 then (if tableIndex.val < 200 then ![.h 35, .h 29, .h 198] else (if tableIndex.val < 201 then ![.h 48, .h 41, .h 199] else ![.h 63, .h 55, .h 200])) else (if tableIndex.val < 203 then ![.h 80, .h 71, .h 201] else (if tableIndex.val < 204 then ![.h 99, .h 89, .h 202] else ![.h 120, .h 109, .h 203]))) else (if tableIndex.val < 208 then (if tableIndex.val < 206 then ![.h 143, .h 131, .h 204] else (if tableIndex.val < 207 then ![.h 168, .h 155, .h 205] else ![.h 194, .h 181, .h 206])) else (if tableIndex.val < 209 then ![.h 5, .h 3, .c 12] else (if tableIndex.val < 210 then ![.h 11, .h 8, .h 208] else ![.h 19, .h 15, .h 209]))))) else (if tableIndex.val < 223 then (if tableIndex.val < 217 then (if tableIndex.val < 214 then (if tableIndex.val < 212 then ![.h 29, .h 24, .h 210] else (if tableIndex.val < 213 then ![.h 41, .h 35, .h 211] else ![.h 55, .h 48, .h 212])) else (if tableIndex.val < 215 then ![.h 71, .h 63, .h 213] else (if tableIndex.val < 216 then ![.h 89, .h 80, .h 214] else ![.h 109, .h 99, .h 215]))) else (if tableIndex.val < 220 then (if tableIndex.val < 218 then ![.h 131, .h 120, .h 216] else (if tableIndex.val < 219 then ![.h 155, .h 143, .h 217] else ![.h 181, .h 168, .h 218])) else (if tableIndex.val < 221 then ![.h 207, .h 194, .h 219] else (if tableIndex.val < 222 then ![.h 8, .h 5, .c 11] else ![.h 15, .h 11, .h 221])))) else (if tableIndex.val < 229 then (if tableIndex.val < 226 then (if tableIndex.val < 224 then ![.h 24, .h 19, .h 222] else (if tableIndex.val < 225 then ![.h 35, .h 29, .h 223] else ![.h 48, .h 41, .h 224])) else (if tableIndex.val < 227 then ![.h 63, .h 55, .h 225] else (if tableIndex.val < 228 then ![.h 80, .h 71, .h 226] else ![.h 99, .h 89, .h 227]))) else (if tableIndex.val < 232 then (if tableIndex.val < 230 then ![.h 120, .h 109, .h 228] else (if tableIndex.val < 231 then ![.h 143, .h 131, .h 229] else ![.h 168, .h 155, .h 230])) else (if tableIndex.val < 233 then ![.h 194, .h 181, .h 231] else (if tableIndex.val < 234 then ![.h 220, .h 207, .h 232] else ![.h 11, .h 8, .c 10])))))) else (if tableIndex.val < 258 then (if tableIndex.val < 246 then (if tableIndex.val < 240 then (if tableIndex.val < 237 then (if tableIndex.val < 236 then ![.h 19, .h 15, .h 234] else ![.h 29, .h 24, .h 235]) else (if tableIndex.val < 238 then ![.h 41, .h 35, .h 236] else (if tableIndex.val < 239 then ![.h 55, .h 48, .h 237] else ![.h 71, .h 63, .h 238]))) else (if tableIndex.val < 243 then (if tableIndex.val < 241 then ![.h 89, .h 80, .h 239] else (if tableIndex.val < 242 then ![.h 109, .h 99, .h 240] else ![.h 131, .h 120, .h 241])) else (if tableIndex.val < 244 then ![.h 155, .h 143, .h 242] else (if tableIndex.val < 245 then ![.h 181, .h 168, .h 243] else ![.h 207, .h 194, .h 244])))) else (if tableIndex.val < 252 then (if tableIndex.val < 249 then (if tableIndex.val < 247 then ![.h 233, .h 220, .h 245] else (if tableIndex.val < 248 then ![.h 15, .h 11, .c 9] else ![.h 24, .h 19, .h 247])) else (if tableIndex.val < 250 then ![.h 35, .h 29, .h 248] else (if tableIndex.val < 251 then ![.h 48, .h 41, .h 249] else ![.h 63, .h 55, .h 250]))) else (if tableIndex.val < 255 then (if tableIndex.val < 253 then ![.h 80, .h 71, .h 251] else (if tableIndex.val < 254 then ![.h 99, .h 89, .h 252] else ![.h 120, .h 109, .h 253])) else (if tableIndex.val < 256 then ![.h 143, .h 131, .h 254] else (if tableIndex.val < 257 then ![.h 168, .h 155, .h 255] else ![.h 194, .h 181, .h 256]))))) else (if tableIndex.val < 270 then (if tableIndex.val < 264 then (if tableIndex.val < 261 then (if tableIndex.val < 259 then ![.h 220, .h 207, .h 257] else (if tableIndex.val < 260 then ![.h 246, .h 233, .h 258] else ![.h 19, .h 15, .c 8])) else (if tableIndex.val < 262 then ![.h 29, .h 24, .h 260] else (if tableIndex.val < 263 then ![.h 41, .h 35, .h 261] else ![.h 55, .h 48, .h 262]))) else (if tableIndex.val < 267 then (if tableIndex.val < 265 then ![.h 71, .h 63, .h 263] else (if tableIndex.val < 266 then ![.h 89, .h 80, .h 264] else ![.h 109, .h 99, .h 265])) else (if tableIndex.val < 268 then ![.h 131, .h 120, .h 266] else (if tableIndex.val < 269 then ![.h 155, .h 143, .h 267] else ![.h 181, .h 168, .h 268])))) else (if tableIndex.val < 276 then (if tableIndex.val < 273 then (if tableIndex.val < 271 then ![.h 207, .h 194, .h 269] else (if tableIndex.val < 272 then ![.h 233, .h 220, .h 270] else ![.h 259, .h 246, .h 271])) else (if tableIndex.val < 274 then ![.h 24, .h 19, .c 7] else (if tableIndex.val < 275 then ![.h 35, .h 29, .h 273] else ![.h 48, .h 41, .h 274]))) else (if tableIndex.val < 279 then (if tableIndex.val < 277 then ![.h 63, .h 55, .h 275] else (if tableIndex.val < 278 then ![.h 80, .h 71, .h 276] else ![.h 99, .h 89, .h 277])) else (if tableIndex.val < 280 then ![.h 120, .h 109, .h 278] else (if tableIndex.val < 281 then ![.h 143, .h 131, .h 279] else ![.h 168, .h 155, .h 280]))))))) else (if tableIndex.val < 329 then (if tableIndex.val < 305 then (if tableIndex.val < 293 then (if tableIndex.val < 287 then (if tableIndex.val < 284 then (if tableIndex.val < 283 then ![.h 194, .h 181, .h 281] else ![.h 220, .h 207, .h 282]) else (if tableIndex.val < 285 then ![.h 246, .h 233, .h 283] else (if tableIndex.val < 286 then ![.h 272, .h 259, .h 284] else ![.h 29, .h 24, .c 6]))) else (if tableIndex.val < 290 then (if tableIndex.val < 288 then ![.h 41, .h 35, .h 286] else (if tableIndex.val < 289 then ![.h 55, .h 48, .h 287] else ![.h 71, .h 63, .h 288])) else (if tableIndex.val < 291 then ![.h 89, .h 80, .h 289] else (if tableIndex.val < 292 then ![.h 109, .h 99, .h 290] else ![.h 131, .h 120, .h 291])))) else (if tableIndex.val < 299 then (if tableIndex.val < 296 then (if tableIndex.val < 294 then ![.h 155, .h 143, .h 292] else (if tableIndex.val < 295 then ![.h 181, .h 168, .h 293] else ![.h 207, .h 194, .h 294])) else (if tableIndex.val < 297 then ![.h 233, .h 220, .h 295] else (if tableIndex.val < 298 then ![.h 259, .h 246, .h 296] else ![.h 285, .h 272, .h 297]))) else (if tableIndex.val < 302 then (if tableIndex.val < 300 then ![.h 35, .h 29, .c 5] else (if tableIndex.val < 301 then ![.h 48, .h 41, .h 299] else ![.h 63, .h 55, .h 300])) else (if tableIndex.val < 303 then ![.h 80, .h 71, .h 301] else (if tableIndex.val < 304 then ![.h 99, .h 89, .h 302] else ![.h 120, .h 109, .h 303]))))) else (if tableIndex.val < 317 then (if tableIndex.val < 311 then (if tableIndex.val < 308 then (if tableIndex.val < 306 then ![.h 143, .h 131, .h 304] else (if tableIndex.val < 307 then ![.h 168, .h 155, .h 305] else ![.h 194, .h 181, .h 306])) else (if tableIndex.val < 309 then ![.h 220, .h 207, .h 307] else (if tableIndex.val < 310 then ![.h 246, .h 233, .h 308] else ![.h 272, .h 259, .h 309]))) else (if tableIndex.val < 314 then (if tableIndex.val < 312 then ![.h 298, .h 285, .h 310] else (if tableIndex.val < 313 then ![.h 41, .h 35, .c 4] else ![.h 55, .h 48, .h 312])) else (if tableIndex.val < 315 then ![.h 71, .h 63, .h 313] else (if tableIndex.val < 316 then ![.h 89, .h 80, .h 314] else ![.h 109, .h 99, .h 315])))) else (if tableIndex.val < 323 then (if tableIndex.val < 320 then (if tableIndex.val < 318 then ![.h 131, .h 120, .h 316] else (if tableIndex.val < 319 then ![.h 155, .h 143, .h 317] else ![.h 181, .h 168, .h 318])) else (if tableIndex.val < 321 then ![.h 207, .h 194, .h 319] else (if tableIndex.val < 322 then ![.h 233, .h 220, .h 320] else ![.h 259, .h 246, .h 321]))) else (if tableIndex.val < 326 then (if tableIndex.val < 324 then ![.h 285, .h 272, .h 322] else (if tableIndex.val < 325 then ![.h 311, .h 298, .h 323] else ![.h 48, .h 41, .c 3])) else (if tableIndex.val < 327 then ![.h 63, .h 55, .h 325] else (if tableIndex.val < 328 then ![.h 80, .h 71, .h 326] else ![.h 99, .h 89, .h 327])))))) else (if tableIndex.val < 353 then (if tableIndex.val < 341 then (if tableIndex.val < 335 then (if tableIndex.val < 332 then (if tableIndex.val < 330 then ![.h 120, .h 109, .h 328] else (if tableIndex.val < 331 then ![.h 143, .h 131, .h 329] else ![.h 168, .h 155, .h 330])) else (if tableIndex.val < 333 then ![.h 194, .h 181, .h 331] else (if tableIndex.val < 334 then ![.h 220, .h 207, .h 332] else ![.h 246, .h 233, .h 333]))) else (if tableIndex.val < 338 then (if tableIndex.val < 336 then ![.h 272, .h 259, .h 334] else (if tableIndex.val < 337 then ![.h 298, .h 285, .h 335] else ![.h 324, .h 311, .h 336])) else (if tableIndex.val < 339 then ![.h 55, .h 48, .c 2] else (if tableIndex.val < 340 then ![.h 71, .h 63, .h 338] else ![.h 89, .h 80, .h 339])))) else (if tableIndex.val < 347 then (if tableIndex.val < 344 then (if tableIndex.val < 342 then ![.h 109, .h 99, .h 340] else (if tableIndex.val < 343 then ![.h 131, .h 120, .h 341] else ![.h 155, .h 143, .h 342])) else (if tableIndex.val < 345 then ![.h 181, .h 168, .h 343] else (if tableIndex.val < 346 then ![.h 207, .h 194, .h 344] else ![.h 233, .h 220, .h 345]))) else (if tableIndex.val < 350 then (if tableIndex.val < 348 then ![.h 259, .h 246, .h 346] else (if tableIndex.val < 349 then ![.h 285, .h 272, .h 347] else ![.h 311, .h 298, .h 348])) else (if tableIndex.val < 351 then ![.h 337, .h 324, .h 349] else (if tableIndex.val < 352 then ![.h 55, .h 48, .c 1] else ![.h 71, .h 63, .h 351]))))) else (if tableIndex.val < 365 then (if tableIndex.val < 359 then (if tableIndex.val < 356 then (if tableIndex.val < 354 then ![.h 89, .h 80, .h 352] else (if tableIndex.val < 355 then ![.h 109, .h 99, .h 353] else ![.h 131, .h 120, .h 354])) else (if tableIndex.val < 357 then ![.h 155, .h 143, .h 355] else (if tableIndex.val < 358 then ![.h 181, .h 168, .h 356] else ![.h 207, .h 194, .h 357]))) else (if tableIndex.val < 362 then (if tableIndex.val < 360 then ![.h 233, .h 220, .h 358] else (if tableIndex.val < 361 then ![.h 259, .h 246, .h 359] else ![.h 285, .h 272, .h 360])) else (if tableIndex.val < 363 then ![.h 311, .h 298, .h 361] else (if tableIndex.val < 364 then ![.h 337, .h 324, .h 362] else ![.h 55, .h 48, .c 0])))) else (if tableIndex.val < 371 then (if tableIndex.val < 368 then (if tableIndex.val < 366 then ![.h 71, .h 63, .h 364] else (if tableIndex.val < 367 then ![.h 89, .h 80, .h 365] else ![.h 109, .h 99, .h 366])) else (if tableIndex.val < 369 then ![.h 131, .h 120, .h 367] else (if tableIndex.val < 370 then ![.h 155, .h 143, .h 368] else ![.h 181, .h 168, .h 369]))) else (if tableIndex.val < 374 then (if tableIndex.val < 372 then ![.h 207, .h 194, .h 370] else (if tableIndex.val < 373 then ![.h 233, .h 220, .h 371] else ![.h 259, .h 246, .h 372])) else (if tableIndex.val < 375 then ![.h 285, .h 272, .h 373] else (if tableIndex.val < 376 then ![.h 311, .h 298, .h 374] else ![.h 337, .h 324, .h 375]))))))))))

/-- The three block tops, in root-slot order. -/
def top : Fin 3 → Fin 377 := ![376, 363, 350]

theorem top_injective : Function.Injective top := by
  decide

/-! ## Graph names and static costs -/

/-- Graph names: chain sources and stages, compress/hash/value triples of the
block hash nodes, and the root input and hash. -/
inductive Name where
  | src (b : Fin 1) (k : Fin 42)
  | ci (b : Fin 1) (k : Fin 42) (t : Fin 24)
  | ch (b : Fin 1) (k : Fin 42) (t : Fin 24)
  | cv (b : Fin 1) (k : Fin 42) (t : Fin 24)
  | hc (b : Fin 1) (j : Fin 377)
  | hh (b : Fin 1) (j : Fin 377)
  | hv (b : Fin 1) (j : Fin 377)
  | rc
  | rh
  deriving DecidableEq, Fintype

/-- Number of graph nodes. -/
def nodeCount : ℕ := 4199

namespace Name

/-- A compact topological numbering. -/
def idx : Name → ℕ
  | src _ k => 73 * k
  | ci _ k t => 73 * k + 1 + 3 * t
  | ch _ k t => 73 * k + 2 + 3 * t
  | cv _ k t => 73 * k + 3 + 3 * t

  | hc b j => 3066 + 1131 * b + 3 * j
  | hh b j => 3067 + 1131 * b + 3 * j
  | hv b j => 3068 + 1131 * b + 3 * j
  | rc => 4197
  | rh => 4198

theorem idx_lt (n : Name) : n.idx < nodeCount := by
  cases n <;> simp only [idx, nodeCount] <;> omega

theorem idx_injective : Function.Injective idx := by
  intro m n h
  cases m <;> cases n <;> simp_all [idx, Fin.ext_iff] <;> omega

def fin (n : Name) : Fin nodeCount := ⟨n.idx, n.idx_lt⟩

theorem fin_injective : Function.Injective fin := by
  intro m n h
  apply idx_injective
  exact congrArg Fin.val h

/-- Bit length of the value stored at a node. -/
def len : Name → ℕ
  | src _ _ => 129
  | ci _ _ _ => 145
  | ch _ _ _ => 256
  | cv _ _ _ => 129
  | hc _ _ => 16 + 129 * 3
  | hh _ _ => 256
  | hv _ _ => 129
  | rc => 17 + 129 * 3
  | rh => 256

/-- SHA-256 compression cost at each hash-output node. -/
def cost : Name → ℕ
  | ch _ _ _ => 1
  | hh _ _ => 1
  | rh => 1
  | _ => 0

end Name

/-- The value node feeding chain stage `t`. -/
def prev (b : Fin 1) (k : Fin 42) (t : Fin 24) : Name :=
  if h : t.val = 0 then .src b k else .cv b k ⟨t.val - 1, by omega⟩

/-- Position zero discloses a source; positive position `p` discloses the
output of chain hash `p-1`. -/
def chainNode (b : Fin 1) (k : Fin 42) (p : Fin 25) : Name :=
  if h : p.val = 0 then .src b k else .cv b k ⟨p.val - 1, by omega⟩

theorem prev_eq_chainNode (b : Fin 1) (k : Fin 42) (t : Fin 24) :
    prev b k t = chainNode b k t.castSucc := by
  unfold prev chainNode
  split_ifs <;> simp_all

@[simp] theorem chainNode_len (b : Fin 1) (k : Fin 42) (p : Fin 25) :
    (chainNode b k p).len = 129 := by
  unfold chainNode
  split_ifs <;> rfl

theorem chainNode_pair_injective {b b' : Fin 1} {k k' : Fin 42} {p p' : Fin 25}
    (h : chainNode b k p = chainNode b' k' p') : b = b' ∧ k = k' ∧ p = p' := by
  unfold chainNode at h
  split_ifs at h with hp hp'
  · obtain ⟨hb, hk⟩ := Name.src.inj h
    exact ⟨hb, hk, Fin.ext (by omega)⟩
  · obtain ⟨hb, hk, ht⟩ := Name.cv.inj h
    have := congrArg Fin.val ht
    simp only at this
    exact ⟨hb, hk, Fin.ext (by omega)⟩

theorem hc_len_ne (b : Fin 1) (j : Fin 377) : (Name.hc b j).len ≠ 129 := by
  simp only [Name.len]
  omega

/-- The root input in slot `r`: top `r % 3` of block `r / 3`. -/
def rootIn (r : Fin 3) : Name :=
  .hv ⟨r.val / 3, by omega⟩ (top ⟨r.val % 3, by omega⟩)

theorem rootIn_mk (b : Fin 1) (s : Fin 3) :
    rootIn ⟨3 * b.val + s.val, by omega⟩ = .hv b (top s) := by
  have h1 : (3 * b.val + s.val) / 3 = b.val := by omega
  have h2 : (3 * b.val + s.val) % 3 = s.val := by omega
  simp only [rootIn, h1, h2]

theorem rootIn_injective : Function.Injective rootIn := by
  intro r r' h
  simp only [rootIn, Name.hv.injEq] at h
  obtain ⟨hb, hs⟩ := h
  have hb' := congrArg Fin.val hb
  have hs' := congrArg Fin.val (top_injective hs)
  simp only at hb' hs'
  exact Fin.ext (by omega)

/-- Static key-generation cost. -/
def keygenCost : ℕ := 42 * 24 + 377 + 1

theorem keygenCost_eq : keygenCost = 1386 := by norm_num [keygenCost]

theorem sum_name_cost : (∑ n : Name, n.cost) = keygenCost := by decide +kernel

/-! ## Needed kids and shapes -/



end OptimalOTS.WeightedConstruction.LongChain91
