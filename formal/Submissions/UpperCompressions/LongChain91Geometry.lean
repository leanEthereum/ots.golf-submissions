import Submissions.UpperCompressions.ProofBundle00

/-!
# Global shared-DAG research geometry

One block has 42 length-24 chains and 381 hash nodes under three tops.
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
  | h (j : Fin 381)
  deriving DecidableEq, Fintype

/-! Lookup tables are balanced `if` trees on the index. -/

def kidRow (i : ℕ) : Fin 3 → Kid :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then ![.c 41, .c 41, .c 40] else ![.h 0, .c 41, .c 39]) else (if i < 3 then ![.c 41, .c 41, .c 38] else (if i < 4 then ![.h 0, .h 1, .h 2] else ![.h 0, .c 41, .c 37]))) else (if i < 8 then (if i < 6 then ![.h 1, .h 3, .h 4] else (if i < 7 then ![.c 41, .c 41, .c 36] else ![.h 1, .h 0, .h 6])) else (if i < 9 then ![.h 3, .h 5, .h 7] else (if i < 10 then ![.h 0, .c 41, .c 35] else ![.h 3, .h 1, .h 9])))) else (if i < 17 then (if i < 14 then (if i < 12 then ![.h 8, .h 5, .h 10] else (if i < 13 then ![.h 1, .h 1, .c 34] else ![.c 41, .h 0, .h 12])) else (if i < 15 then ![.h 3, .h 5, .h 13] else (if i < 16 then ![.h 11, .h 8, .h 14] else ![.h 3, .c 41, .c 33]))) else (if i < 20 then (if i < 18 then ![.h 0, .h 1, .h 16] else (if i < 19 then ![.h 8, .h 5, .h 17] else ![.h 15, .h 11, .h 18])) else (if i < 21 then ![.h 0, .h 0, .c 32] else (if i < 22 then ![.h 1, .c 41, .h 20] else ![.h 5, .h 3, .h 21]))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then ![.h 8, .h 11, .h 22] else (if i < 25 then ![.h 19, .h 15, .h 23] else ![.h 0, .c 41, .c 31])) else (if i < 27 then ![.h 3, .h 1, .h 25] else (if i < 28 then ![.h 5, .h 8, .h 26] else ![.h 11, .h 15, .h 27]))) else (if i < 32 then (if i < 30 then ![.h 24, .h 19, .h 28] else (if i < 31 then ![.c 41, .c 41, .c 30] else ![.h 1, .h 0, .h 30])) else (if i < 33 then ![.h 5, .h 3, .h 31] else (if i < 34 then ![.h 11, .h 8, .h 32] else ![.h 15, .h 19, .h 33])))) else (if i < 41 then (if i < 38 then (if i < 36 then ![.h 24, .h 29, .h 34] else (if i < 37 then ![.h 0, .c 41, .c 29] else ![.h 3, .h 1, .h 36])) else (if i < 39 then ![.h 15, .h 11, .h 37] else (if i < 40 then ![.h 8, .h 5, .h 38] else ![.h 24, .h 19, .h 39]))) else (if i < 44 then (if i < 42 then ![.h 35, .h 29, .h 40] else (if i < 43 then ![.c 41, .c 41, .c 28] else ![.h 3, .h 5, .h 42])) else (if i < 45 then ![.h 1, .h 0, .h 43] else (if i < 46 then ![.h 8, .h 11, .h 44] else ![.h 19, .h 15, .h 45])))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then ![.h 24, .h 29, .h 46] else (if i < 49 then ![.h 41, .h 35, .h 47] else ![.h 0, .c 41, .c 27])) else (if i < 51 then ![.h 3, .h 1, .h 49] else (if i < 52 then ![.h 8, .h 5, .h 50] else ![.h 24, .h 19, .h 51]))) else (if i < 56 then (if i < 54 then ![.h 15, .h 11, .h 52] else (if i < 55 then ![.h 35, .h 29, .h 53] else ![.h 41, .h 48, .h 54])) else (if i < 57 then ![.c 41, .c 41, .c 26] else (if i < 58 then ![.h 1, .h 0, .h 56] else ![.h 11, .h 8, .h 57])))) else (if i < 65 then (if i < 62 then (if i < 60 then ![.h 5, .h 3, .h 58] else (if i < 61 then ![.h 19, .h 15, .h 59] else ![.h 29, .h 24, .h 60])) else (if i < 63 then ![.h 41, .h 35, .h 61] else (if i < 64 then ![.h 55, .h 48, .h 62] else ![.h 0, .c 41, .c 25]))) else (if i < 68 then (if i < 66 then ![.h 8, .h 5, .h 64] else (if i < 67 then ![.h 3, .h 1, .h 65] else ![.h 15, .h 11, .h 66])) else (if i < 69 then ![.h 24, .h 19, .h 67] else (if i < 70 then ![.h 35, .h 29, .h 68] else ![.h 41, .h 48, .h 69]))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then ![.h 55, .h 63, .h 70] else (if i < 73 then ![.c 41, .c 41, .c 24] else ![.h 1, .h 3, .h 72])) else (if i < 75 then ![.h 5, .h 0, .h 73] else (if i < 76 then ![.h 8, .h 11, .h 74] else ![.h 19, .h 15, .h 75]))) else (if i < 80 then (if i < 78 then ![.h 41, .h 35, .h 76] else (if i < 79 then ![.h 24, .h 29, .h 77] else ![.h 55, .h 48, .h 78])) else (if i < 81 then ![.h 63, .h 71, .h 79] else (if i < 82 then ![.h 0, .c 41, .c 23] else ![.h 8, .h 5, .h 81])))) else (if i < 89 then (if i < 86 then (if i < 84 then ![.h 15, .h 11, .h 82] else (if i < 85 then ![.h 3, .h 1, .h 83] else ![.h 29, .h 35, .h 84])) else (if i < 87 then ![.h 24, .h 19, .h 85] else (if i < 88 then ![.h 41, .h 48, .h 86] else ![.h 55, .h 63, .h 87]))) else (if i < 92 then (if i < 90 then ![.h 71, .h 80, .h 88] else (if i < 91 then ![.c 41, .c 41, .c 22] else ![.h 0, .h 1, .h 90])) else (if i < 93 then ![.h 3, .h 5, .h 91] else (if i < 94 then ![.h 19, .h 15, .h 92] else ![.h 41, .h 24, .h 93]))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then ![.h 11, .h 8, .h 94] else ![.h 29, .h 35, .h 95]) else (if i < 98 then ![.h 55, .h 48, .h 96] else (if i < 99 then ![.h 63, .h 71, .h 97] else ![.h 80, .h 89, .h 98]))) else (if i < 103 then (if i < 101 then ![.h 0, .c 41, .c 21] else (if i < 102 then ![.h 8, .h 5, .h 100] else ![.h 3, .h 1, .h 101])) else (if i < 104 then ![.h 15, .h 11, .h 102] else (if i < 105 then ![.h 19, .h 24, .h 103] else ![.h 35, .h 29, .h 104])))) else (if i < 112 then (if i < 109 then (if i < 107 then ![.h 41, .h 48, .h 105] else (if i < 108 then ![.h 63, .h 55, .h 106] else ![.h 80, .h 71, .h 107])) else (if i < 110 then ![.h 99, .h 89, .h 108] else (if i < 111 then ![.c 41, .c 41, .c 20] else ![.h 5, .h 3, .h 110]))) else (if i < 115 then (if i < 113 then ![.h 0, .h 1, .h 111] else (if i < 114 then ![.h 11, .h 8, .h 112] else ![.h 29, .h 24, .h 113])) else (if i < 116 then ![.h 19, .h 15, .h 114] else (if i < 117 then ![.h 63, .h 71, .h 115] else ![.h 41, .h 35, .h 116]))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then ![.h 48, .h 55, .h 117] else (if i < 120 then ![.h 89, .h 80, .h 118] else ![.h 109, .h 99, .h 119])) else (if i < 122 then ![.h 15, .h 8, .c 19] else (if i < 123 then ![.h 11, .h 5, .h 121] else ![.c 41, .h 0, .h 122]))) else (if i < 127 then (if i < 125 then ![.h 3, .h 1, .h 123] else (if i < 126 then ![.h 35, .h 29, .h 124] else ![.h 24, .h 19, .h 125])) else (if i < 128 then ![.h 48, .h 41, .h 126] else (if i < 129 then ![.h 63, .h 55, .h 127] else ![.h 80, .h 71, .h 128])))) else (if i < 136 then (if i < 133 then (if i < 131 then ![.h 99, .h 89, .h 129] else (if i < 132 then ![.h 120, .h 109, .h 130] else ![.c 41, .c 41, .c 18])) else (if i < 134 then ![.h 1, .h 0, .h 132] else (if i < 135 then ![.h 11, .h 8, .h 133] else ![.h 5, .h 29, .h 134]))) else (if i < 139 then (if i < 137 then ![.h 24, .h 3, .h 135] else (if i < 138 then ![.h 55, .h 48, .h 136] else ![.h 19, .h 15, .h 137])) else (if i < 140 then ![.h 41, .h 35, .h 138] else (if i < 141 then ![.h 89, .h 80, .h 139] else ![.h 71, .h 63, .h 140])))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then ![.h 109, .h 99, .h 141] else (if i < 144 then ![.h 131, .h 120, .h 142] else ![.h 15, .h 1, .c 17])) else (if i < 146 then ![.h 0, .c 41, .h 144] else (if i < 147 then ![.h 8, .h 5, .h 145] else ![.h 24, .h 19, .h 146]))) else (if i < 151 then (if i < 149 then ![.h 3, .h 11, .h 147] else (if i < 150 then ![.h 41, .h 48, .h 148] else ![.h 35, .h 29, .h 149])) else (if i < 152 then ![.h 55, .h 63, .h 150] else (if i < 153 then ![.h 80, .h 71, .h 151] else ![.h 99, .h 89, .h 152])))) else (if i < 160 then (if i < 157 then (if i < 155 then ![.h 120, .h 109, .h 153] else (if i < 156 then ![.h 143, .h 131, .h 154] else ![.h 0, .c 41, .c 16])) else (if i < 158 then ![.h 11, .h 8, .h 156] else (if i < 159 then ![.h 24, .h 29, .h 157] else ![.h 5, .h 3, .h 158]))) else (if i < 163 then (if i < 161 then ![.h 48, .h 55, .h 159] else (if i < 162 then ![.h 15, .h 19, .h 160] else ![.h 41, .h 35, .h 161])) else (if i < 164 then ![.h 71, .h 63, .h 162] else (if i < 165 then ![.h 89, .h 80, .h 163] else ![.h 99, .h 109, .h 164]))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then ![.h 131, .h 120, .h 165] else (if i < 168 then ![.h 155, .h 143, .h 166] else ![.h 8, .h 1, .c 15])) else (if i < 170 then ![.h 15, .h 11, .h 168] else (if i < 171 then ![.h 24, .h 19, .h 169] else ![.h 35, .h 29, .h 170]))) else (if i < 175 then (if i < 173 then ![.h 48, .h 41, .h 171] else (if i < 174 then ![.h 80, .h 55, .h 172] else ![.h 63, .h 71, .h 173])) else (if i < 176 then ![.h 99, .h 89, .h 174] else (if i < 177 then ![.h 120, .h 109, .h 175] else ![.h 131, .h 143, .h 176])))) else (if i < 184 then (if i < 181 then (if i < 179 then ![.h 167, .h 155, .h 177] else (if i < 180 then ![.c 41, .c 41, .c 14] else ![.h 1, .h 0, .h 179])) else (if i < 182 then ![.h 5, .h 3, .h 180] else (if i < 183 then ![.h 8, .h 11, .h 181] else ![.h 71, .h 63, .h 182]))) else (if i < 187 then (if i < 185 then ![.h 29, .h 24, .h 183] else (if i < 186 then ![.h 48, .h 55, .h 184] else ![.h 41, .h 35, .h 185])) else (if i < 188 then ![.h 99, .h 109, .h 186] else (if i < 189 then ![.h 89, .h 80, .h 187] else ![.h 120, .h 131, .h 188])))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then ![.h 143, .h 155, .h 189] else ![.h 167, .h 178, .h 190]) else (if i < 193 then ![.h 15, .h 19, .c 13] else (if i < 194 then ![.h 3, .h 1, .h 192] else ![.h 8, .h 5, .h 193]))) else (if i < 198 then (if i < 196 then ![.h 63, .h 55, .h 194] else (if i < 197 then ![.h 24, .h 11, .h 195] else ![.h 35, .h 29, .h 196])) else (if i < 199 then ![.h 48, .h 41, .h 197] else (if i < 200 then ![.h 99, .h 89, .h 198] else ![.h 80, .h 71, .h 199])))) else (if i < 207 then (if i < 204 then (if i < 202 then ![.h 120, .h 109, .h 200] else (if i < 203 then ![.h 131, .h 143, .h 201] else ![.h 167, .h 155, .h 202])) else (if i < 205 then ![.h 178, .h 191, .h 203] else (if i < 206 then ![.h 11, .h 8, .c 12] else ![.h 5, .h 3, .h 205]))) else (if i < 210 then (if i < 208 then ![.h 29, .h 24, .h 206] else (if i < 209 then ![.h 41, .h 35, .h 207] else ![.h 55, .h 48, .h 208])) else (if i < 211 then ![.h 71, .h 63, .h 209] else (if i < 212 then ![.h 89, .h 80, .h 210] else ![.h 109, .h 99, .h 211]))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then ![.h 155, .h 143, .h 212] else (if i < 215 then ![.h 131, .h 120, .h 213] else ![.h 178, .h 167, .h 214])) else (if i < 217 then ![.h 204, .h 191, .h 215] else (if i < 218 then ![.h 15, .h 11, .c 11] else ![.h 1, .h 3, .h 217]))) else (if i < 222 then (if i < 220 then ![.h 48, .h 41, .h 218] else (if i < 221 then ![.h 29, .h 35, .h 219] else ![.h 24, .h 19, .h 220])) else (if i < 223 then ![.h 63, .h 55, .h 221] else (if i < 224 then ![.h 99, .h 89, .h 222] else ![.h 71, .h 80, .h 223])))) else (if i < 231 then (if i < 228 then (if i < 226 then ![.h 120, .h 109, .h 224] else (if i < 227 then ![.h 143, .h 131, .h 225] else ![.h 155, .h 167, .h 226])) else (if i < 229 then ![.h 191, .h 178, .h 227] else (if i < 230 then ![.h 216, .h 204, .h 228] else ![.h 29, .h 29, .c 10]))) else (if i < 234 then (if i < 232 then ![.h 11, .h 11, .h 230] else (if i < 233 then ![.h 5, .h 3, .h 231] else ![.h 41, .h 35, .h 232])) else (if i < 235 then ![.h 19, .h 15, .h 233] else (if i < 236 then ![.h 55, .h 48, .h 234] else ![.h 89, .h 80, .h 235])))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then ![.h 63, .h 71, .h 236] else (if i < 239 then ![.h 99, .h 109, .h 237] else ![.h 131, .h 120, .h 238])) else (if i < 241 then ![.h 155, .h 143, .h 239] else (if i < 242 then ![.h 167, .h 178, .h 240] else ![.h 204, .h 191, .h 241]))) else (if i < 246 then (if i < 244 then ![.h 216, .h 229, .h 242] else (if i < 245 then ![.h 35, .h 29, .c 9] else ![.h 3, .h 5, .h 244])) else (if i < 247 then ![.h 15, .h 19, .h 245] else (if i < 248 then ![.h 63, .h 55, .h 246] else ![.h 48, .h 41, .h 247])))) else (if i < 255 then (if i < 252 then (if i < 250 then ![.h 80, .h 120, .h 248] else (if i < 251 then ![.h 71, .h 109, .h 249] else ![.h 99, .h 89, .h 250])) else (if i < 253 then ![.h 143, .h 131, .h 251] else (if i < 254 then ![.h 155, .h 167, .h 252] else ![.h 178, .h 191, .h 253]))) else (if i < 258 then (if i < 256 then ![.h 204, .h 216, .h 254] else (if i < 257 then ![.h 229, .h 243, .h 255] else ![.h 29, .h 24, .c 8])) else (if i < 259 then ![.h 19, .h 15, .h 257] else (if i < 260 then ![.h 55, .h 48, .h 258] else ![.h 71, .h 63, .h 259]))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then ![.h 41, .h 35, .h 260] else (if i < 263 then ![.h 131, .h 120, .h 261] else ![.h 80, .h 89, .h 262])) else (if i < 265 then ![.h 109, .h 99, .h 263] else (if i < 266 then ![.h 155, .h 143, .h 264] else ![.h 178, .h 167, .h 265]))) else (if i < 270 then (if i < 268 then ![.h 191, .h 204, .h 266] else (if i < 269 then ![.h 229, .h 216, .h 267] else ![.h 243, .h 256, .h 268])) else (if i < 271 then ![.h 5, .h 3, .c 7] else (if i < 272 then ![.h 35, .h 29, .h 270] else ![.h 80, .h 71, .h 271])))) else (if i < 279 then (if i < 276 then (if i < 274 then ![.h 48, .h 41, .h 272] else (if i < 275 then ![.h 63, .h 55, .h 273] else ![.h 99, .h 89, .h 274])) else (if i < 277 then ![.h 120, .h 109, .h 275] else (if i < 278 then ![.h 167, .h 155, .h 276] else ![.h 143, .h 131, .h 277]))) else (if i < 282 then (if i < 280 then ![.h 191, .h 178, .h 278] else (if i < 281 then ![.h 216, .h 204, .h 279] else ![.h 229, .h 243, .h 280])) else (if i < 283 then ![.h 256, .h 269, .h 281] else (if i < 284 then ![.h 5, .h 3, .c 6] else ![.h 24, .h 19, .h 283]))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then ![.h 41, .h 35, .h 284] else (if i < 287 then ![.h 131, .h 120, .h 285] else ![.h 55, .h 48, .h 286])) else (if i < 289 then ![.h 63, .h 71, .h 287] else (if i < 290 then ![.h 99, .h 109, .h 288] else ![.h 89, .h 80, .h 289]))) else (if i < 294 then (if i < 292 then ![.h 178, .h 167, .h 290] else (if i < 293 then ![.h 143, .h 155, .h 291] else ![.h 204, .h 191, .h 292])) else (if i < 295 then ![.h 229, .h 216, .h 293] else (if i < 296 then ![.h 256, .h 243, .h 294] else ![.h 282, .h 269, .h 295])))) else (if i < 303 then (if i < 300 then (if i < 298 then ![.h 24, .h 296, .c 5] else (if i < 299 then ![.h 35, .h 29, .h 297] else ![.h 229, .h 229, .h 298])) else (if i < 301 then ![.h 55, .h 63, .h 299] else (if i < 302 then ![.h 48, .h 41, .h 300] else ![.h 89, .h 99, .h 301]))) else (if i < 306 then (if i < 304 then ![.h 80, .h 71, .h 302] else (if i < 305 then ![.h 120, .h 109, .h 303] else ![.h 143, .h 131, .h 304])) else (if i < 307 then ![.h 167, .h 155, .h 305] else (if i < 308 then ![.h 178, .h 191, .h 306] else ![.h 216, .h 204, .h 307]))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then ![.h 269, .h 256, .h 308] else (if i < 311 then ![.h 282, .h 243, .h 309] else ![.h 55, .h 48, .c 4])) else (if i < 313 then ![.h 89, .h 80, .h 311] else (if i < 314 then ![.h 41, .h 35, .h 312] else ![.h 63, .h 71, .h 313]))) else (if i < 318 then (if i < 316 then ![.h 131, .h 120, .h 314] else (if i < 317 then ![.h 109, .h 99, .h 315] else ![.h 178, .h 167, .h 316])) else (if i < 319 then ![.h 155, .h 143, .h 317] else (if i < 320 then ![.h 204, .h 191, .h 318] else ![.h 229, .h 216, .h 319])))) else (if i < 327 then (if i < 324 then (if i < 322 then ![.h 243, .h 256, .h 320] else (if i < 323 then ![.h 282, .h 269, .h 321] else ![.h 310, .h 296, .h 322])) else (if i < 325 then ![.h 48, .h 48, .c 3] else (if i < 326 then ![.h 41, .h 41, .h 324] else ![.h 35, .h 29, .h 325]))) else (if i < 330 then (if i < 328 then ![.h 24, .h 243, .h 326] else (if i < 329 then ![.h 80, .h 71, .h 327] else ![.h 63, .h 55, .h 328])) else (if i < 331 then ![.h 99, .h 89, .h 329] else (if i < 332 then ![.h 109, .h 120, .h 330] else ![.h 143, .h 131, .h 331])))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then ![.h 155, .h 167, .h 332] else (if i < 335 then ![.h 191, .h 178, .h 333] else ![.h 216, .h 204, .h 334])) else (if i < 337 then ![.h 256, .h 269, .h 335] else (if i < 338 then ![.h 229, .h 282, .h 336] else ![.h 296, .h 310, .h 337]))) else (if i < 342 then (if i < 340 then ![.h 89, .h 89, .c 2] else (if i < 341 then ![.h 41, .h 35, .h 339] else ![.h 71, .h 63, .h 340])) else (if i < 343 then ![.h 131, .h 120, .h 341] else (if i < 344 then ![.h 109, .h 99, .h 342] else ![.h 143, .h 155, .h 343])))) else (if i < 351 then (if i < 348 then (if i < 346 then ![.h 167, .h 178, .h 344] else (if i < 347 then ![.h 204, .h 191, .h 345] else ![.h 229, .h 216, .h 346])) else (if i < 349 then ![.h 256, .h 243, .h 347] else (if i < 350 then ![.h 282, .h 269, .h 348] else ![.h 310, .h 296, .h 349]))) else (if i < 354 then (if i < 352 then ![.h 338, .h 323, .h 350] else (if i < 353 then ![.h 24, .h 24, .c 1] else ![.h 55, .h 48, .h 352])) else (if i < 355 then ![.h 71, .h 63, .h 353] else (if i < 356 then ![.h 99, .h 109, .h 354] else ![.h 89, .h 80, .h 355]))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then ![.h 120, .h 131, .h 356] else (if i < 359 then ![.h 204, .h 143, .h 357] else ![.h 155, .h 191, .h 358])) else (if i < 361 then ![.h 167, .h 178, .h 359] else (if i < 362 then ![.h 229, .h 216, .h 360] else ![.h 256, .h 243, .h 361]))) else (if i < 366 then (if i < 364 then ![.h 269, .h 282, .h 362] else (if i < 365 then ![.h 310, .h 296, .h 363] else ![.h 338, .h 323, .h 364])) else (if i < 367 then ![.h 41, .h 41, .c 0] else (if i < 368 then ![.h 24, .h 24, .h 366] else ![.h 99, .h 131, .h 367])))) else (if i < 375 then (if i < 372 then (if i < 370 then ![.h 55, .h 48, .h 368] else (if i < 371 then ![.h 71, .h 63, .h 369] else ![.h 89, .h 80, .h 370])) else (if i < 373 then ![.h 109, .h 120, .h 371] else (if i < 374 then ![.h 143, .h 155, .h 372] else ![.h 178, .h 167, .h 373]))) else (if i < 378 then (if i < 376 then ![.h 204, .h 191, .h 374] else (if i < 377 then ![.h 216, .h 229, .h 375] else ![.h 256, .h 243, .h 376])) else (if i < 379 then ![.h 282, .h 269, .h 377] else (if i < 380 then ![.h 296, .h 310, .h 378] else ![.h 323, .h 338, .h 379]))))))))) else ![.c 41, .c 41, .c 40]

def kidsHRow (i : ℕ) : Finset (Fin 381) :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then ∅ else {0}) else (if i < 3 then ∅ else (if i < 4 then {0, 1, 2} else {0}))) else (if i < 8 then (if i < 6 then {1, 3, 4} else (if i < 7 then ∅ else {1, 0, 6})) else (if i < 9 then {3, 5, 7} else (if i < 10 then {0} else {3, 1, 9})))) else (if i < 17 then (if i < 14 then (if i < 12 then {8, 5, 10} else (if i < 13 then {1, 1} else {0, 12})) else (if i < 15 then {3, 5, 13} else (if i < 16 then {11, 8, 14} else {3}))) else (if i < 20 then (if i < 18 then {0, 1, 16} else (if i < 19 then {8, 5, 17} else {15, 11, 18})) else (if i < 21 then {0, 0} else (if i < 22 then {1, 20} else {5, 3, 21}))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then {8, 11, 22} else (if i < 25 then {19, 15, 23} else {0})) else (if i < 27 then {3, 1, 25} else (if i < 28 then {5, 8, 26} else {11, 15, 27}))) else (if i < 32 then (if i < 30 then {24, 19, 28} else (if i < 31 then ∅ else {1, 0, 30})) else (if i < 33 then {5, 3, 31} else (if i < 34 then {11, 8, 32} else {15, 19, 33})))) else (if i < 41 then (if i < 38 then (if i < 36 then {24, 29, 34} else (if i < 37 then {0} else {3, 1, 36})) else (if i < 39 then {15, 11, 37} else (if i < 40 then {8, 5, 38} else {24, 19, 39}))) else (if i < 44 then (if i < 42 then {35, 29, 40} else (if i < 43 then ∅ else {3, 5, 42})) else (if i < 45 then {1, 0, 43} else (if i < 46 then {8, 11, 44} else {19, 15, 45})))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then {24, 29, 46} else (if i < 49 then {41, 35, 47} else {0})) else (if i < 51 then {3, 1, 49} else (if i < 52 then {8, 5, 50} else {24, 19, 51}))) else (if i < 56 then (if i < 54 then {15, 11, 52} else (if i < 55 then {35, 29, 53} else {41, 48, 54})) else (if i < 57 then ∅ else (if i < 58 then {1, 0, 56} else {11, 8, 57})))) else (if i < 65 then (if i < 62 then (if i < 60 then {5, 3, 58} else (if i < 61 then {19, 15, 59} else {29, 24, 60})) else (if i < 63 then {41, 35, 61} else (if i < 64 then {55, 48, 62} else {0}))) else (if i < 68 then (if i < 66 then {8, 5, 64} else (if i < 67 then {3, 1, 65} else {15, 11, 66})) else (if i < 69 then {24, 19, 67} else (if i < 70 then {35, 29, 68} else {41, 48, 69}))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then {55, 63, 70} else (if i < 73 then ∅ else {1, 3, 72})) else (if i < 75 then {5, 0, 73} else (if i < 76 then {8, 11, 74} else {19, 15, 75}))) else (if i < 80 then (if i < 78 then {41, 35, 76} else (if i < 79 then {24, 29, 77} else {55, 48, 78})) else (if i < 81 then {63, 71, 79} else (if i < 82 then {0} else {8, 5, 81})))) else (if i < 89 then (if i < 86 then (if i < 84 then {15, 11, 82} else (if i < 85 then {3, 1, 83} else {29, 35, 84})) else (if i < 87 then {24, 19, 85} else (if i < 88 then {41, 48, 86} else {55, 63, 87}))) else (if i < 92 then (if i < 90 then {71, 80, 88} else (if i < 91 then ∅ else {0, 1, 90})) else (if i < 93 then {3, 5, 91} else (if i < 94 then {19, 15, 92} else {41, 24, 93}))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then {11, 8, 94} else {29, 35, 95}) else (if i < 98 then {55, 48, 96} else (if i < 99 then {63, 71, 97} else {80, 89, 98}))) else (if i < 103 then (if i < 101 then {0} else (if i < 102 then {8, 5, 100} else {3, 1, 101})) else (if i < 104 then {15, 11, 102} else (if i < 105 then {19, 24, 103} else {35, 29, 104})))) else (if i < 112 then (if i < 109 then (if i < 107 then {41, 48, 105} else (if i < 108 then {63, 55, 106} else {80, 71, 107})) else (if i < 110 then {99, 89, 108} else (if i < 111 then ∅ else {5, 3, 110}))) else (if i < 115 then (if i < 113 then {0, 1, 111} else (if i < 114 then {11, 8, 112} else {29, 24, 113})) else (if i < 116 then {19, 15, 114} else (if i < 117 then {63, 71, 115} else {41, 35, 116}))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then {48, 55, 117} else (if i < 120 then {89, 80, 118} else {109, 99, 119})) else (if i < 122 then {15, 8} else (if i < 123 then {11, 5, 121} else {0, 122}))) else (if i < 127 then (if i < 125 then {3, 1, 123} else (if i < 126 then {35, 29, 124} else {24, 19, 125})) else (if i < 128 then {48, 41, 126} else (if i < 129 then {63, 55, 127} else {80, 71, 128})))) else (if i < 136 then (if i < 133 then (if i < 131 then {99, 89, 129} else (if i < 132 then {120, 109, 130} else ∅)) else (if i < 134 then {1, 0, 132} else (if i < 135 then {11, 8, 133} else {5, 29, 134}))) else (if i < 139 then (if i < 137 then {24, 3, 135} else (if i < 138 then {55, 48, 136} else {19, 15, 137})) else (if i < 140 then {41, 35, 138} else (if i < 141 then {89, 80, 139} else {71, 63, 140})))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then {109, 99, 141} else (if i < 144 then {131, 120, 142} else {15, 1})) else (if i < 146 then {0, 144} else (if i < 147 then {8, 5, 145} else {24, 19, 146}))) else (if i < 151 then (if i < 149 then {3, 11, 147} else (if i < 150 then {41, 48, 148} else {35, 29, 149})) else (if i < 152 then {55, 63, 150} else (if i < 153 then {80, 71, 151} else {99, 89, 152})))) else (if i < 160 then (if i < 157 then (if i < 155 then {120, 109, 153} else (if i < 156 then {143, 131, 154} else {0})) else (if i < 158 then {11, 8, 156} else (if i < 159 then {24, 29, 157} else {5, 3, 158}))) else (if i < 163 then (if i < 161 then {48, 55, 159} else (if i < 162 then {15, 19, 160} else {41, 35, 161})) else (if i < 164 then {71, 63, 162} else (if i < 165 then {89, 80, 163} else {99, 109, 164}))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then {131, 120, 165} else (if i < 168 then {155, 143, 166} else {8, 1})) else (if i < 170 then {15, 11, 168} else (if i < 171 then {24, 19, 169} else {35, 29, 170}))) else (if i < 175 then (if i < 173 then {48, 41, 171} else (if i < 174 then {80, 55, 172} else {63, 71, 173})) else (if i < 176 then {99, 89, 174} else (if i < 177 then {120, 109, 175} else {131, 143, 176})))) else (if i < 184 then (if i < 181 then (if i < 179 then {167, 155, 177} else (if i < 180 then ∅ else {1, 0, 179})) else (if i < 182 then {5, 3, 180} else (if i < 183 then {8, 11, 181} else {71, 63, 182}))) else (if i < 187 then (if i < 185 then {29, 24, 183} else (if i < 186 then {48, 55, 184} else {41, 35, 185})) else (if i < 188 then {99, 109, 186} else (if i < 189 then {89, 80, 187} else {120, 131, 188})))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then {143, 155, 189} else {167, 178, 190}) else (if i < 193 then {15, 19} else (if i < 194 then {3, 1, 192} else {8, 5, 193}))) else (if i < 198 then (if i < 196 then {63, 55, 194} else (if i < 197 then {24, 11, 195} else {35, 29, 196})) else (if i < 199 then {48, 41, 197} else (if i < 200 then {99, 89, 198} else {80, 71, 199})))) else (if i < 207 then (if i < 204 then (if i < 202 then {120, 109, 200} else (if i < 203 then {131, 143, 201} else {167, 155, 202})) else (if i < 205 then {178, 191, 203} else (if i < 206 then {11, 8} else {5, 3, 205}))) else (if i < 210 then (if i < 208 then {29, 24, 206} else (if i < 209 then {41, 35, 207} else {55, 48, 208})) else (if i < 211 then {71, 63, 209} else (if i < 212 then {89, 80, 210} else {109, 99, 211}))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then {155, 143, 212} else (if i < 215 then {131, 120, 213} else {178, 167, 214})) else (if i < 217 then {204, 191, 215} else (if i < 218 then {15, 11} else {1, 3, 217}))) else (if i < 222 then (if i < 220 then {48, 41, 218} else (if i < 221 then {29, 35, 219} else {24, 19, 220})) else (if i < 223 then {63, 55, 221} else (if i < 224 then {99, 89, 222} else {71, 80, 223})))) else (if i < 231 then (if i < 228 then (if i < 226 then {120, 109, 224} else (if i < 227 then {143, 131, 225} else {155, 167, 226})) else (if i < 229 then {191, 178, 227} else (if i < 230 then {216, 204, 228} else {29, 29}))) else (if i < 234 then (if i < 232 then {11, 11, 230} else (if i < 233 then {5, 3, 231} else {41, 35, 232})) else (if i < 235 then {19, 15, 233} else (if i < 236 then {55, 48, 234} else {89, 80, 235})))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then {63, 71, 236} else (if i < 239 then {99, 109, 237} else {131, 120, 238})) else (if i < 241 then {155, 143, 239} else (if i < 242 then {167, 178, 240} else {204, 191, 241}))) else (if i < 246 then (if i < 244 then {216, 229, 242} else (if i < 245 then {35, 29} else {3, 5, 244})) else (if i < 247 then {15, 19, 245} else (if i < 248 then {63, 55, 246} else {48, 41, 247})))) else (if i < 255 then (if i < 252 then (if i < 250 then {80, 120, 248} else (if i < 251 then {71, 109, 249} else {99, 89, 250})) else (if i < 253 then {143, 131, 251} else (if i < 254 then {155, 167, 252} else {178, 191, 253}))) else (if i < 258 then (if i < 256 then {204, 216, 254} else (if i < 257 then {229, 243, 255} else {29, 24})) else (if i < 259 then {19, 15, 257} else (if i < 260 then {55, 48, 258} else {71, 63, 259}))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then {41, 35, 260} else (if i < 263 then {131, 120, 261} else {80, 89, 262})) else (if i < 265 then {109, 99, 263} else (if i < 266 then {155, 143, 264} else {178, 167, 265}))) else (if i < 270 then (if i < 268 then {191, 204, 266} else (if i < 269 then {229, 216, 267} else {243, 256, 268})) else (if i < 271 then {5, 3} else (if i < 272 then {35, 29, 270} else {80, 71, 271})))) else (if i < 279 then (if i < 276 then (if i < 274 then {48, 41, 272} else (if i < 275 then {63, 55, 273} else {99, 89, 274})) else (if i < 277 then {120, 109, 275} else (if i < 278 then {167, 155, 276} else {143, 131, 277}))) else (if i < 282 then (if i < 280 then {191, 178, 278} else (if i < 281 then {216, 204, 279} else {229, 243, 280})) else (if i < 283 then {256, 269, 281} else (if i < 284 then {5, 3} else {24, 19, 283}))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then {41, 35, 284} else (if i < 287 then {131, 120, 285} else {55, 48, 286})) else (if i < 289 then {63, 71, 287} else (if i < 290 then {99, 109, 288} else {89, 80, 289}))) else (if i < 294 then (if i < 292 then {178, 167, 290} else (if i < 293 then {143, 155, 291} else {204, 191, 292})) else (if i < 295 then {229, 216, 293} else (if i < 296 then {256, 243, 294} else {282, 269, 295})))) else (if i < 303 then (if i < 300 then (if i < 298 then {24, 296} else (if i < 299 then {35, 29, 297} else {229, 229, 298})) else (if i < 301 then {55, 63, 299} else (if i < 302 then {48, 41, 300} else {89, 99, 301}))) else (if i < 306 then (if i < 304 then {80, 71, 302} else (if i < 305 then {120, 109, 303} else {143, 131, 304})) else (if i < 307 then {167, 155, 305} else (if i < 308 then {178, 191, 306} else {216, 204, 307}))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then {269, 256, 308} else (if i < 311 then {282, 243, 309} else {55, 48})) else (if i < 313 then {89, 80, 311} else (if i < 314 then {41, 35, 312} else {63, 71, 313}))) else (if i < 318 then (if i < 316 then {131, 120, 314} else (if i < 317 then {109, 99, 315} else {178, 167, 316})) else (if i < 319 then {155, 143, 317} else (if i < 320 then {204, 191, 318} else {229, 216, 319})))) else (if i < 327 then (if i < 324 then (if i < 322 then {243, 256, 320} else (if i < 323 then {282, 269, 321} else {310, 296, 322})) else (if i < 325 then {48, 48} else (if i < 326 then {41, 41, 324} else {35, 29, 325}))) else (if i < 330 then (if i < 328 then {24, 243, 326} else (if i < 329 then {80, 71, 327} else {63, 55, 328})) else (if i < 331 then {99, 89, 329} else (if i < 332 then {109, 120, 330} else {143, 131, 331})))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then {155, 167, 332} else (if i < 335 then {191, 178, 333} else {216, 204, 334})) else (if i < 337 then {256, 269, 335} else (if i < 338 then {229, 282, 336} else {296, 310, 337}))) else (if i < 342 then (if i < 340 then {89, 89} else (if i < 341 then {41, 35, 339} else {71, 63, 340})) else (if i < 343 then {131, 120, 341} else (if i < 344 then {109, 99, 342} else {143, 155, 343})))) else (if i < 351 then (if i < 348 then (if i < 346 then {167, 178, 344} else (if i < 347 then {204, 191, 345} else {229, 216, 346})) else (if i < 349 then {256, 243, 347} else (if i < 350 then {282, 269, 348} else {310, 296, 349}))) else (if i < 354 then (if i < 352 then {338, 323, 350} else (if i < 353 then {24, 24} else {55, 48, 352})) else (if i < 355 then {71, 63, 353} else (if i < 356 then {99, 109, 354} else {89, 80, 355}))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then {120, 131, 356} else (if i < 359 then {204, 143, 357} else {155, 191, 358})) else (if i < 361 then {167, 178, 359} else (if i < 362 then {229, 216, 360} else {256, 243, 361}))) else (if i < 366 then (if i < 364 then {269, 282, 362} else (if i < 365 then {310, 296, 363} else {338, 323, 364})) else (if i < 367 then {41, 41} else (if i < 368 then {24, 24, 366} else {99, 131, 367})))) else (if i < 375 then (if i < 372 then (if i < 370 then {55, 48, 368} else (if i < 371 then {71, 63, 369} else {89, 80, 370})) else (if i < 373 then {109, 120, 371} else (if i < 374 then {143, 155, 372} else {178, 167, 373}))) else (if i < 378 then (if i < 376 then {204, 191, 374} else (if i < 377 then {216, 229, 375} else {256, 243, 376})) else (if i < 379 then {282, 269, 377} else (if i < 380 then {296, 310, 378} else {323, 338, 379}))))))))) else ∅

def kidsCRow (i : ℕ) : Finset (Fin 42) :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then {41, 41, 40} else {41, 39}) else (if i < 3 then {41, 41, 38} else (if i < 4 then ∅ else {41, 37}))) else (if i < 8 then (if i < 6 then ∅ else (if i < 7 then {41, 41, 36} else ∅)) else (if i < 9 then ∅ else (if i < 10 then {41, 35} else ∅)))) else (if i < 17 then (if i < 14 then (if i < 12 then ∅ else (if i < 13 then {34} else {41})) else (if i < 15 then ∅ else (if i < 16 then ∅ else {41, 33}))) else (if i < 20 then (if i < 18 then ∅ else (if i < 19 then ∅ else ∅)) else (if i < 21 then {32} else (if i < 22 then {41} else ∅))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then ∅ else (if i < 25 then ∅ else {41, 31})) else (if i < 27 then ∅ else (if i < 28 then ∅ else ∅))) else (if i < 32 then (if i < 30 then ∅ else (if i < 31 then {41, 41, 30} else ∅)) else (if i < 33 then ∅ else (if i < 34 then ∅ else ∅)))) else (if i < 41 then (if i < 38 then (if i < 36 then ∅ else (if i < 37 then {41, 29} else ∅)) else (if i < 39 then ∅ else (if i < 40 then ∅ else ∅))) else (if i < 44 then (if i < 42 then ∅ else (if i < 43 then {41, 41, 28} else ∅)) else (if i < 45 then ∅ else (if i < 46 then ∅ else ∅)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then ∅ else (if i < 49 then ∅ else {41, 27})) else (if i < 51 then ∅ else (if i < 52 then ∅ else ∅))) else (if i < 56 then (if i < 54 then ∅ else (if i < 55 then ∅ else ∅)) else (if i < 57 then {41, 41, 26} else (if i < 58 then ∅ else ∅)))) else (if i < 65 then (if i < 62 then (if i < 60 then ∅ else (if i < 61 then ∅ else ∅)) else (if i < 63 then ∅ else (if i < 64 then ∅ else {41, 25}))) else (if i < 68 then (if i < 66 then ∅ else (if i < 67 then ∅ else ∅)) else (if i < 69 then ∅ else (if i < 70 then ∅ else ∅))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then ∅ else (if i < 73 then {41, 41, 24} else ∅)) else (if i < 75 then ∅ else (if i < 76 then ∅ else ∅))) else (if i < 80 then (if i < 78 then ∅ else (if i < 79 then ∅ else ∅)) else (if i < 81 then ∅ else (if i < 82 then {41, 23} else ∅)))) else (if i < 89 then (if i < 86 then (if i < 84 then ∅ else (if i < 85 then ∅ else ∅)) else (if i < 87 then ∅ else (if i < 88 then ∅ else ∅))) else (if i < 92 then (if i < 90 then ∅ else (if i < 91 then {41, 41, 22} else ∅)) else (if i < 93 then ∅ else (if i < 94 then ∅ else ∅))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then ∅ else ∅) else (if i < 98 then ∅ else (if i < 99 then ∅ else ∅))) else (if i < 103 then (if i < 101 then {41, 21} else (if i < 102 then ∅ else ∅)) else (if i < 104 then ∅ else (if i < 105 then ∅ else ∅)))) else (if i < 112 then (if i < 109 then (if i < 107 then ∅ else (if i < 108 then ∅ else ∅)) else (if i < 110 then ∅ else (if i < 111 then {41, 41, 20} else ∅))) else (if i < 115 then (if i < 113 then ∅ else (if i < 114 then ∅ else ∅)) else (if i < 116 then ∅ else (if i < 117 then ∅ else ∅))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then ∅ else (if i < 120 then ∅ else ∅)) else (if i < 122 then {19} else (if i < 123 then ∅ else {41}))) else (if i < 127 then (if i < 125 then ∅ else (if i < 126 then ∅ else ∅)) else (if i < 128 then ∅ else (if i < 129 then ∅ else ∅)))) else (if i < 136 then (if i < 133 then (if i < 131 then ∅ else (if i < 132 then ∅ else {41, 41, 18})) else (if i < 134 then ∅ else (if i < 135 then ∅ else ∅))) else (if i < 139 then (if i < 137 then ∅ else (if i < 138 then ∅ else ∅)) else (if i < 140 then ∅ else (if i < 141 then ∅ else ∅)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then ∅ else (if i < 144 then ∅ else {17})) else (if i < 146 then {41} else (if i < 147 then ∅ else ∅))) else (if i < 151 then (if i < 149 then ∅ else (if i < 150 then ∅ else ∅)) else (if i < 152 then ∅ else (if i < 153 then ∅ else ∅)))) else (if i < 160 then (if i < 157 then (if i < 155 then ∅ else (if i < 156 then ∅ else {41, 16})) else (if i < 158 then ∅ else (if i < 159 then ∅ else ∅))) else (if i < 163 then (if i < 161 then ∅ else (if i < 162 then ∅ else ∅)) else (if i < 164 then ∅ else (if i < 165 then ∅ else ∅))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then ∅ else (if i < 168 then ∅ else {15})) else (if i < 170 then ∅ else (if i < 171 then ∅ else ∅))) else (if i < 175 then (if i < 173 then ∅ else (if i < 174 then ∅ else ∅)) else (if i < 176 then ∅ else (if i < 177 then ∅ else ∅)))) else (if i < 184 then (if i < 181 then (if i < 179 then ∅ else (if i < 180 then {41, 41, 14} else ∅)) else (if i < 182 then ∅ else (if i < 183 then ∅ else ∅))) else (if i < 187 then (if i < 185 then ∅ else (if i < 186 then ∅ else ∅)) else (if i < 188 then ∅ else (if i < 189 then ∅ else ∅)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then ∅ else ∅) else (if i < 193 then {13} else (if i < 194 then ∅ else ∅))) else (if i < 198 then (if i < 196 then ∅ else (if i < 197 then ∅ else ∅)) else (if i < 199 then ∅ else (if i < 200 then ∅ else ∅)))) else (if i < 207 then (if i < 204 then (if i < 202 then ∅ else (if i < 203 then ∅ else ∅)) else (if i < 205 then ∅ else (if i < 206 then {12} else ∅))) else (if i < 210 then (if i < 208 then ∅ else (if i < 209 then ∅ else ∅)) else (if i < 211 then ∅ else (if i < 212 then ∅ else ∅))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then ∅ else (if i < 215 then ∅ else ∅)) else (if i < 217 then ∅ else (if i < 218 then {11} else ∅))) else (if i < 222 then (if i < 220 then ∅ else (if i < 221 then ∅ else ∅)) else (if i < 223 then ∅ else (if i < 224 then ∅ else ∅)))) else (if i < 231 then (if i < 228 then (if i < 226 then ∅ else (if i < 227 then ∅ else ∅)) else (if i < 229 then ∅ else (if i < 230 then ∅ else {10}))) else (if i < 234 then (if i < 232 then ∅ else (if i < 233 then ∅ else ∅)) else (if i < 235 then ∅ else (if i < 236 then ∅ else ∅)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then ∅ else (if i < 239 then ∅ else ∅)) else (if i < 241 then ∅ else (if i < 242 then ∅ else ∅))) else (if i < 246 then (if i < 244 then ∅ else (if i < 245 then {9} else ∅)) else (if i < 247 then ∅ else (if i < 248 then ∅ else ∅)))) else (if i < 255 then (if i < 252 then (if i < 250 then ∅ else (if i < 251 then ∅ else ∅)) else (if i < 253 then ∅ else (if i < 254 then ∅ else ∅))) else (if i < 258 then (if i < 256 then ∅ else (if i < 257 then ∅ else {8})) else (if i < 259 then ∅ else (if i < 260 then ∅ else ∅))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then ∅ else (if i < 263 then ∅ else ∅)) else (if i < 265 then ∅ else (if i < 266 then ∅ else ∅))) else (if i < 270 then (if i < 268 then ∅ else (if i < 269 then ∅ else ∅)) else (if i < 271 then {7} else (if i < 272 then ∅ else ∅)))) else (if i < 279 then (if i < 276 then (if i < 274 then ∅ else (if i < 275 then ∅ else ∅)) else (if i < 277 then ∅ else (if i < 278 then ∅ else ∅))) else (if i < 282 then (if i < 280 then ∅ else (if i < 281 then ∅ else ∅)) else (if i < 283 then ∅ else (if i < 284 then {6} else ∅))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then ∅ else (if i < 287 then ∅ else ∅)) else (if i < 289 then ∅ else (if i < 290 then ∅ else ∅))) else (if i < 294 then (if i < 292 then ∅ else (if i < 293 then ∅ else ∅)) else (if i < 295 then ∅ else (if i < 296 then ∅ else ∅)))) else (if i < 303 then (if i < 300 then (if i < 298 then {5} else (if i < 299 then ∅ else ∅)) else (if i < 301 then ∅ else (if i < 302 then ∅ else ∅))) else (if i < 306 then (if i < 304 then ∅ else (if i < 305 then ∅ else ∅)) else (if i < 307 then ∅ else (if i < 308 then ∅ else ∅))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then ∅ else (if i < 311 then ∅ else {4})) else (if i < 313 then ∅ else (if i < 314 then ∅ else ∅))) else (if i < 318 then (if i < 316 then ∅ else (if i < 317 then ∅ else ∅)) else (if i < 319 then ∅ else (if i < 320 then ∅ else ∅)))) else (if i < 327 then (if i < 324 then (if i < 322 then ∅ else (if i < 323 then ∅ else ∅)) else (if i < 325 then {3} else (if i < 326 then ∅ else ∅))) else (if i < 330 then (if i < 328 then ∅ else (if i < 329 then ∅ else ∅)) else (if i < 331 then ∅ else (if i < 332 then ∅ else ∅)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then ∅ else (if i < 335 then ∅ else ∅)) else (if i < 337 then ∅ else (if i < 338 then ∅ else ∅))) else (if i < 342 then (if i < 340 then {2} else (if i < 341 then ∅ else ∅)) else (if i < 343 then ∅ else (if i < 344 then ∅ else ∅)))) else (if i < 351 then (if i < 348 then (if i < 346 then ∅ else (if i < 347 then ∅ else ∅)) else (if i < 349 then ∅ else (if i < 350 then ∅ else ∅))) else (if i < 354 then (if i < 352 then ∅ else (if i < 353 then {1} else ∅)) else (if i < 355 then ∅ else (if i < 356 then ∅ else ∅))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then ∅ else (if i < 359 then ∅ else ∅)) else (if i < 361 then ∅ else (if i < 362 then ∅ else ∅))) else (if i < 366 then (if i < 364 then ∅ else (if i < 365 then ∅ else ∅)) else (if i < 367 then {0} else (if i < 368 then ∅ else ∅)))) else (if i < 375 then (if i < 372 then (if i < 370 then ∅ else (if i < 371 then ∅ else ∅)) else (if i < 373 then ∅ else (if i < 374 then ∅ else ∅))) else (if i < 378 then (if i < 376 then ∅ else (if i < 377 then ∅ else ∅)) else (if i < 379 then ∅ else (if i < 380 then ∅ else ∅))))))))) else ∅

def privateOwnerCRow (i : ℕ) : Option (Fin 381) :=
  if i < 42 then (if i < 21 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then some 366 else some 352) else (if i < 3 then some 339 else (if i < 4 then some 324 else some 311))) else (if i < 7 then (if i < 6 then some 297 else some 283) else (if i < 8 then some 270 else (if i < 9 then some 257 else some 244)))) else (if i < 15 then (if i < 12 then (if i < 11 then some 230 else some 217) else (if i < 13 then some 205 else (if i < 14 then some 192 else some 179))) else (if i < 18 then (if i < 16 then some 168 else (if i < 17 then some 156 else some 144)) else (if i < 19 then some 132 else (if i < 20 then some 121 else some 110))))) else (if i < 31 then (if i < 26 then (if i < 23 then (if i < 22 then some 100 else some 90) else (if i < 24 then some 81 else (if i < 25 then some 72 else some 64))) else (if i < 28 then (if i < 27 then some 56 else some 49) else (if i < 29 then some 42 else (if i < 30 then some 36 else some 30)))) else (if i < 36 then (if i < 33 then (if i < 32 then some 25 else some 20) else (if i < 34 then some 16 else (if i < 35 then some 12 else some 9))) else (if i < 39 then (if i < 37 then some 6 else (if i < 38 then some 4 else some 2)) else (if i < 40 then some 1 else (if i < 41 then some 0 else none)))))) else none

def privateOwnerHRow (i : ℕ) : Option (Fin 381) :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then none else none) else (if i < 3 then some 3 else (if i < 4 then none else some 5))) else (if i < 8 then (if i < 6 then none else (if i < 7 then some 7 else some 8)) else (if i < 9 then none else (if i < 10 then some 10 else some 11)))) else (if i < 17 then (if i < 14 then (if i < 12 then none else (if i < 13 then some 13 else some 14)) else (if i < 15 then some 15 else (if i < 16 then none else some 17))) else (if i < 20 then (if i < 18 then some 18 else (if i < 19 then some 19 else none)) else (if i < 21 then some 21 else (if i < 22 then some 22 else some 23))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then some 24 else (if i < 25 then none else some 26)) else (if i < 27 then some 27 else (if i < 28 then some 28 else some 29))) else (if i < 32 then (if i < 30 then none else (if i < 31 then some 31 else some 32)) else (if i < 33 then some 33 else (if i < 34 then some 34 else some 35)))) else (if i < 41 then (if i < 38 then (if i < 36 then none else (if i < 37 then some 37 else some 38)) else (if i < 39 then some 39 else (if i < 40 then some 40 else some 41))) else (if i < 44 then (if i < 42 then none else (if i < 43 then some 43 else some 44)) else (if i < 45 then some 45 else (if i < 46 then some 46 else some 47)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then some 48 else (if i < 49 then none else some 50)) else (if i < 51 then some 51 else (if i < 52 then some 52 else some 53))) else (if i < 56 then (if i < 54 then some 54 else (if i < 55 then some 55 else none)) else (if i < 57 then some 57 else (if i < 58 then some 58 else some 59)))) else (if i < 65 then (if i < 62 then (if i < 60 then some 60 else (if i < 61 then some 61 else some 62)) else (if i < 63 then some 63 else (if i < 64 then none else some 65))) else (if i < 68 then (if i < 66 then some 66 else (if i < 67 then some 67 else some 68)) else (if i < 69 then some 69 else (if i < 70 then some 70 else some 71))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then none else (if i < 73 then some 73 else some 74)) else (if i < 75 then some 75 else (if i < 76 then some 76 else some 77))) else (if i < 80 then (if i < 78 then some 78 else (if i < 79 then some 79 else some 80)) else (if i < 81 then none else (if i < 82 then some 82 else some 83)))) else (if i < 89 then (if i < 86 then (if i < 84 then some 84 else (if i < 85 then some 85 else some 86)) else (if i < 87 then some 87 else (if i < 88 then some 88 else some 89))) else (if i < 92 then (if i < 90 then none else (if i < 91 then some 91 else some 92)) else (if i < 93 then some 93 else (if i < 94 then some 94 else some 95))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then some 96 else some 97) else (if i < 98 then some 98 else (if i < 99 then some 99 else none))) else (if i < 103 then (if i < 101 then some 101 else (if i < 102 then some 102 else some 103)) else (if i < 104 then some 104 else (if i < 105 then some 105 else some 106)))) else (if i < 112 then (if i < 109 then (if i < 107 then some 107 else (if i < 108 then some 108 else some 109)) else (if i < 110 then none else (if i < 111 then some 111 else some 112))) else (if i < 115 then (if i < 113 then some 113 else (if i < 114 then some 114 else some 115)) else (if i < 116 then some 116 else (if i < 117 then some 117 else some 118))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then some 119 else (if i < 120 then some 120 else none)) else (if i < 122 then some 122 else (if i < 123 then some 123 else some 124))) else (if i < 127 then (if i < 125 then some 125 else (if i < 126 then some 126 else some 127)) else (if i < 128 then some 128 else (if i < 129 then some 129 else some 130)))) else (if i < 136 then (if i < 133 then (if i < 131 then some 131 else (if i < 132 then none else some 133)) else (if i < 134 then some 134 else (if i < 135 then some 135 else some 136))) else (if i < 139 then (if i < 137 then some 137 else (if i < 138 then some 138 else some 139)) else (if i < 140 then some 140 else (if i < 141 then some 141 else some 142)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then some 143 else (if i < 144 then none else some 145)) else (if i < 146 then some 146 else (if i < 147 then some 147 else some 148))) else (if i < 151 then (if i < 149 then some 149 else (if i < 150 then some 150 else some 151)) else (if i < 152 then some 152 else (if i < 153 then some 153 else some 154)))) else (if i < 160 then (if i < 157 then (if i < 155 then some 155 else (if i < 156 then none else some 157)) else (if i < 158 then some 158 else (if i < 159 then some 159 else some 160))) else (if i < 163 then (if i < 161 then some 161 else (if i < 162 then some 162 else some 163)) else (if i < 164 then some 164 else (if i < 165 then some 165 else some 166))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then some 167 else (if i < 168 then none else some 169)) else (if i < 170 then some 170 else (if i < 171 then some 171 else some 172))) else (if i < 175 then (if i < 173 then some 173 else (if i < 174 then some 174 else some 175)) else (if i < 176 then some 176 else (if i < 177 then some 177 else some 178)))) else (if i < 184 then (if i < 181 then (if i < 179 then none else (if i < 180 then some 180 else some 181)) else (if i < 182 then some 182 else (if i < 183 then some 183 else some 184))) else (if i < 187 then (if i < 185 then some 185 else (if i < 186 then some 186 else some 187)) else (if i < 188 then some 188 else (if i < 189 then some 189 else some 190)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then some 191 else none) else (if i < 193 then some 193 else (if i < 194 then some 194 else some 195))) else (if i < 198 then (if i < 196 then some 196 else (if i < 197 then some 197 else some 198)) else (if i < 199 then some 199 else (if i < 200 then some 200 else some 201)))) else (if i < 207 then (if i < 204 then (if i < 202 then some 202 else (if i < 203 then some 203 else some 204)) else (if i < 205 then none else (if i < 206 then some 206 else some 207))) else (if i < 210 then (if i < 208 then some 208 else (if i < 209 then some 209 else some 210)) else (if i < 211 then some 211 else (if i < 212 then some 212 else some 213))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then some 214 else (if i < 215 then some 215 else some 216)) else (if i < 217 then none else (if i < 218 then some 218 else some 219))) else (if i < 222 then (if i < 220 then some 220 else (if i < 221 then some 221 else some 222)) else (if i < 223 then some 223 else (if i < 224 then some 224 else some 225)))) else (if i < 231 then (if i < 228 then (if i < 226 then some 226 else (if i < 227 then some 227 else some 228)) else (if i < 229 then some 229 else (if i < 230 then none else some 231))) else (if i < 234 then (if i < 232 then some 232 else (if i < 233 then some 233 else some 234)) else (if i < 235 then some 235 else (if i < 236 then some 236 else some 237)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then some 238 else (if i < 239 then some 239 else some 240)) else (if i < 241 then some 241 else (if i < 242 then some 242 else some 243))) else (if i < 246 then (if i < 244 then none else (if i < 245 then some 245 else some 246)) else (if i < 247 then some 247 else (if i < 248 then some 248 else some 249)))) else (if i < 255 then (if i < 252 then (if i < 250 then some 250 else (if i < 251 then some 251 else some 252)) else (if i < 253 then some 253 else (if i < 254 then some 254 else some 255))) else (if i < 258 then (if i < 256 then some 256 else (if i < 257 then none else some 258)) else (if i < 259 then some 259 else (if i < 260 then some 260 else some 261))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then some 262 else (if i < 263 then some 263 else some 264)) else (if i < 265 then some 265 else (if i < 266 then some 266 else some 267))) else (if i < 270 then (if i < 268 then some 268 else (if i < 269 then some 269 else none)) else (if i < 271 then some 271 else (if i < 272 then some 272 else some 273)))) else (if i < 279 then (if i < 276 then (if i < 274 then some 274 else (if i < 275 then some 275 else some 276)) else (if i < 277 then some 277 else (if i < 278 then some 278 else some 279))) else (if i < 282 then (if i < 280 then some 280 else (if i < 281 then some 281 else some 282)) else (if i < 283 then none else (if i < 284 then some 284 else some 285))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then some 286 else (if i < 287 then some 287 else some 288)) else (if i < 289 then some 289 else (if i < 290 then some 290 else some 291))) else (if i < 294 then (if i < 292 then some 292 else (if i < 293 then some 293 else some 294)) else (if i < 295 then some 295 else (if i < 296 then some 296 else none)))) else (if i < 303 then (if i < 300 then (if i < 298 then some 298 else (if i < 299 then some 299 else some 300)) else (if i < 301 then some 301 else (if i < 302 then some 302 else some 303))) else (if i < 306 then (if i < 304 then some 304 else (if i < 305 then some 305 else some 306)) else (if i < 307 then some 307 else (if i < 308 then some 308 else some 309))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then some 310 else (if i < 311 then none else some 312)) else (if i < 313 then some 313 else (if i < 314 then some 314 else some 315))) else (if i < 318 then (if i < 316 then some 316 else (if i < 317 then some 317 else some 318)) else (if i < 319 then some 319 else (if i < 320 then some 320 else some 321)))) else (if i < 327 then (if i < 324 then (if i < 322 then some 322 else (if i < 323 then some 323 else none)) else (if i < 325 then some 325 else (if i < 326 then some 326 else some 327))) else (if i < 330 then (if i < 328 then some 328 else (if i < 329 then some 329 else some 330)) else (if i < 331 then some 331 else (if i < 332 then some 332 else some 333)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then some 334 else (if i < 335 then some 335 else some 336)) else (if i < 337 then some 337 else (if i < 338 then some 338 else none))) else (if i < 342 then (if i < 340 then some 340 else (if i < 341 then some 341 else some 342)) else (if i < 343 then some 343 else (if i < 344 then some 344 else some 345)))) else (if i < 351 then (if i < 348 then (if i < 346 then some 346 else (if i < 347 then some 347 else some 348)) else (if i < 349 then some 349 else (if i < 350 then some 350 else some 351))) else (if i < 354 then (if i < 352 then none else (if i < 353 then some 353 else some 354)) else (if i < 355 then some 355 else (if i < 356 then some 356 else some 357))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then some 358 else (if i < 359 then some 359 else some 360)) else (if i < 361 then some 361 else (if i < 362 then some 362 else some 363))) else (if i < 366 then (if i < 364 then some 364 else (if i < 365 then some 365 else none)) else (if i < 367 then some 367 else (if i < 368 then some 368 else some 369)))) else (if i < 375 then (if i < 372 then (if i < 370 then some 370 else (if i < 371 then some 371 else some 372)) else (if i < 373 then some 373 else (if i < 374 then some 374 else some 375))) else (if i < 378 then (if i < 376 then some 376 else (if i < 377 then some 377 else some 378)) else (if i < 379 then some 379 else (if i < 380 then some 380 else none))))))))) else none

def kidIsTopRow (i : ℕ) : Bool :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then false else false) else (if i < 3 then false else (if i < 4 then false else false))) else (if i < 8 then (if i < 6 then false else (if i < 7 then false else false)) else (if i < 9 then false else (if i < 10 then false else false)))) else (if i < 17 then (if i < 14 then (if i < 12 then false else (if i < 13 then false else false)) else (if i < 15 then false else (if i < 16 then false else false))) else (if i < 20 then (if i < 18 then false else (if i < 19 then false else false)) else (if i < 21 then false else (if i < 22 then false else false))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then false else (if i < 25 then false else false)) else (if i < 27 then false else (if i < 28 then false else false))) else (if i < 32 then (if i < 30 then false else (if i < 31 then false else false)) else (if i < 33 then false else (if i < 34 then false else false)))) else (if i < 41 then (if i < 38 then (if i < 36 then false else (if i < 37 then false else false)) else (if i < 39 then false else (if i < 40 then false else false))) else (if i < 44 then (if i < 42 then false else (if i < 43 then false else false)) else (if i < 45 then false else (if i < 46 then false else false)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then false else (if i < 49 then false else false)) else (if i < 51 then false else (if i < 52 then false else false))) else (if i < 56 then (if i < 54 then false else (if i < 55 then false else false)) else (if i < 57 then false else (if i < 58 then false else false)))) else (if i < 65 then (if i < 62 then (if i < 60 then false else (if i < 61 then false else false)) else (if i < 63 then false else (if i < 64 then false else false))) else (if i < 68 then (if i < 66 then false else (if i < 67 then false else false)) else (if i < 69 then false else (if i < 70 then false else false))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then false else (if i < 73 then false else false)) else (if i < 75 then false else (if i < 76 then false else false))) else (if i < 80 then (if i < 78 then false else (if i < 79 then false else false)) else (if i < 81 then false else (if i < 82 then false else false)))) else (if i < 89 then (if i < 86 then (if i < 84 then false else (if i < 85 then false else false)) else (if i < 87 then false else (if i < 88 then false else false))) else (if i < 92 then (if i < 90 then false else (if i < 91 then false else false)) else (if i < 93 then false else (if i < 94 then false else false))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then false else false) else (if i < 98 then false else (if i < 99 then false else false))) else (if i < 103 then (if i < 101 then false else (if i < 102 then false else false)) else (if i < 104 then false else (if i < 105 then false else false)))) else (if i < 112 then (if i < 109 then (if i < 107 then false else (if i < 108 then false else false)) else (if i < 110 then false else (if i < 111 then false else false))) else (if i < 115 then (if i < 113 then false else (if i < 114 then false else false)) else (if i < 116 then false else (if i < 117 then false else false))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then false else (if i < 120 then false else false)) else (if i < 122 then false else (if i < 123 then false else false))) else (if i < 127 then (if i < 125 then false else (if i < 126 then false else false)) else (if i < 128 then false else (if i < 129 then false else false)))) else (if i < 136 then (if i < 133 then (if i < 131 then false else (if i < 132 then false else false)) else (if i < 134 then false else (if i < 135 then false else false))) else (if i < 139 then (if i < 137 then false else (if i < 138 then false else false)) else (if i < 140 then false else (if i < 141 then false else false)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then false else (if i < 144 then false else false)) else (if i < 146 then false else (if i < 147 then false else false))) else (if i < 151 then (if i < 149 then false else (if i < 150 then false else false)) else (if i < 152 then false else (if i < 153 then false else false)))) else (if i < 160 then (if i < 157 then (if i < 155 then false else (if i < 156 then false else false)) else (if i < 158 then false else (if i < 159 then false else false))) else (if i < 163 then (if i < 161 then false else (if i < 162 then false else false)) else (if i < 164 then false else (if i < 165 then false else false))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then false else (if i < 168 then false else false)) else (if i < 170 then false else (if i < 171 then false else false))) else (if i < 175 then (if i < 173 then false else (if i < 174 then false else false)) else (if i < 176 then false else (if i < 177 then false else false)))) else (if i < 184 then (if i < 181 then (if i < 179 then false else (if i < 180 then false else false)) else (if i < 182 then false else (if i < 183 then false else false))) else (if i < 187 then (if i < 185 then false else (if i < 186 then false else false)) else (if i < 188 then false else (if i < 189 then false else false)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then false else false) else (if i < 193 then false else (if i < 194 then false else false))) else (if i < 198 then (if i < 196 then false else (if i < 197 then false else false)) else (if i < 199 then false else (if i < 200 then false else false)))) else (if i < 207 then (if i < 204 then (if i < 202 then false else (if i < 203 then false else false)) else (if i < 205 then false else (if i < 206 then false else false))) else (if i < 210 then (if i < 208 then false else (if i < 209 then false else false)) else (if i < 211 then false else (if i < 212 then false else false))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then false else (if i < 215 then false else false)) else (if i < 217 then false else (if i < 218 then false else false))) else (if i < 222 then (if i < 220 then false else (if i < 221 then false else false)) else (if i < 223 then false else (if i < 224 then false else false)))) else (if i < 231 then (if i < 228 then (if i < 226 then false else (if i < 227 then false else false)) else (if i < 229 then false else (if i < 230 then false else false))) else (if i < 234 then (if i < 232 then false else (if i < 233 then false else false)) else (if i < 235 then false else (if i < 236 then false else false)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then false else (if i < 239 then false else false)) else (if i < 241 then false else (if i < 242 then false else false))) else (if i < 246 then (if i < 244 then false else (if i < 245 then false else false)) else (if i < 247 then false else (if i < 248 then false else false)))) else (if i < 255 then (if i < 252 then (if i < 250 then false else (if i < 251 then false else false)) else (if i < 253 then false else (if i < 254 then false else false))) else (if i < 258 then (if i < 256 then false else (if i < 257 then false else false)) else (if i < 259 then false else (if i < 260 then false else false))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then false else (if i < 263 then false else false)) else (if i < 265 then false else (if i < 266 then false else false))) else (if i < 270 then (if i < 268 then false else (if i < 269 then false else false)) else (if i < 271 then false else (if i < 272 then false else false)))) else (if i < 279 then (if i < 276 then (if i < 274 then false else (if i < 275 then false else false)) else (if i < 277 then false else (if i < 278 then false else false))) else (if i < 282 then (if i < 280 then false else (if i < 281 then false else false)) else (if i < 283 then false else (if i < 284 then false else false))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then false else (if i < 287 then false else false)) else (if i < 289 then false else (if i < 290 then false else false))) else (if i < 294 then (if i < 292 then false else (if i < 293 then false else false)) else (if i < 295 then false else (if i < 296 then false else false)))) else (if i < 303 then (if i < 300 then (if i < 298 then false else (if i < 299 then false else false)) else (if i < 301 then false else (if i < 302 then false else false))) else (if i < 306 then (if i < 304 then false else (if i < 305 then false else false)) else (if i < 307 then false else (if i < 308 then false else false))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then false else (if i < 311 then false else false)) else (if i < 313 then false else (if i < 314 then false else false))) else (if i < 318 then (if i < 316 then false else (if i < 317 then false else false)) else (if i < 319 then false else (if i < 320 then false else false)))) else (if i < 327 then (if i < 324 then (if i < 322 then false else (if i < 323 then false else false)) else (if i < 325 then false else (if i < 326 then false else false))) else (if i < 330 then (if i < 328 then false else (if i < 329 then false else false)) else (if i < 331 then false else (if i < 332 then false else false)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then false else (if i < 335 then false else false)) else (if i < 337 then false else (if i < 338 then false else false))) else (if i < 342 then (if i < 340 then false else (if i < 341 then false else false)) else (if i < 343 then false else (if i < 344 then false else false)))) else (if i < 351 then (if i < 348 then (if i < 346 then false else (if i < 347 then false else false)) else (if i < 349 then false else (if i < 350 then false else false))) else (if i < 354 then (if i < 352 then true else (if i < 353 then false else false)) else (if i < 355 then false else (if i < 356 then false else false))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then false else (if i < 359 then false else false)) else (if i < 361 then false else (if i < 362 then false else false))) else (if i < 366 then (if i < 364 then false else (if i < 365 then false else true)) else (if i < 367 then false else (if i < 368 then false else false)))) else (if i < 375 then (if i < 372 then (if i < 370 then false else (if i < 371 then false else false)) else (if i < 373 then false else (if i < 374 then false else false))) else (if i < 378 then (if i < 376 then false else (if i < 377 then false else false)) else (if i < 379 then false else (if i < 380 then false else true))))))))) else false

def privatePathIndexRow (i : ℕ) : Fin 42 :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 40 else 39) else (if i < 3 then 38 else (if i < 4 then 38 else 37))) else (if i < 8 then (if i < 6 then 37 else (if i < 7 then 36 else 36)) else (if i < 9 then 36 else (if i < 10 then 35 else 35)))) else (if i < 17 then (if i < 14 then (if i < 12 then 35 else (if i < 13 then 34 else 34)) else (if i < 15 then 34 else (if i < 16 then 34 else 33))) else (if i < 20 then (if i < 18 then 33 else (if i < 19 then 33 else 33)) else (if i < 21 then 32 else (if i < 22 then 32 else 32))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 32 else (if i < 25 then 32 else 31)) else (if i < 27 then 31 else (if i < 28 then 31 else 31))) else (if i < 32 then (if i < 30 then 31 else (if i < 31 then 30 else 30)) else (if i < 33 then 30 else (if i < 34 then 30 else 30)))) else (if i < 41 then (if i < 38 then (if i < 36 then 30 else (if i < 37 then 29 else 29)) else (if i < 39 then 29 else (if i < 40 then 29 else 29))) else (if i < 44 then (if i < 42 then 29 else (if i < 43 then 28 else 28)) else (if i < 45 then 28 else (if i < 46 then 28 else 28)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then 28 else (if i < 49 then 28 else 27)) else (if i < 51 then 27 else (if i < 52 then 27 else 27))) else (if i < 56 then (if i < 54 then 27 else (if i < 55 then 27 else 27)) else (if i < 57 then 26 else (if i < 58 then 26 else 26)))) else (if i < 65 then (if i < 62 then (if i < 60 then 26 else (if i < 61 then 26 else 26)) else (if i < 63 then 26 else (if i < 64 then 26 else 25))) else (if i < 68 then (if i < 66 then 25 else (if i < 67 then 25 else 25)) else (if i < 69 then 25 else (if i < 70 then 25 else 25))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then 25 else (if i < 73 then 24 else 24)) else (if i < 75 then 24 else (if i < 76 then 24 else 24))) else (if i < 80 then (if i < 78 then 24 else (if i < 79 then 24 else 24)) else (if i < 81 then 24 else (if i < 82 then 23 else 23)))) else (if i < 89 then (if i < 86 then (if i < 84 then 23 else (if i < 85 then 23 else 23)) else (if i < 87 then 23 else (if i < 88 then 23 else 23))) else (if i < 92 then (if i < 90 then 23 else (if i < 91 then 22 else 22)) else (if i < 93 then 22 else (if i < 94 then 22 else 22))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then 22 else 22) else (if i < 98 then 22 else (if i < 99 then 22 else 22))) else (if i < 103 then (if i < 101 then 21 else (if i < 102 then 21 else 21)) else (if i < 104 then 21 else (if i < 105 then 21 else 21)))) else (if i < 112 then (if i < 109 then (if i < 107 then 21 else (if i < 108 then 21 else 21)) else (if i < 110 then 21 else (if i < 111 then 20 else 20))) else (if i < 115 then (if i < 113 then 20 else (if i < 114 then 20 else 20)) else (if i < 116 then 20 else (if i < 117 then 20 else 20))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then 20 else (if i < 120 then 20 else 20)) else (if i < 122 then 19 else (if i < 123 then 19 else 19))) else (if i < 127 then (if i < 125 then 19 else (if i < 126 then 19 else 19)) else (if i < 128 then 19 else (if i < 129 then 19 else 19)))) else (if i < 136 then (if i < 133 then (if i < 131 then 19 else (if i < 132 then 19 else 18)) else (if i < 134 then 18 else (if i < 135 then 18 else 18))) else (if i < 139 then (if i < 137 then 18 else (if i < 138 then 18 else 18)) else (if i < 140 then 18 else (if i < 141 then 18 else 18)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then 18 else (if i < 144 then 18 else 17)) else (if i < 146 then 17 else (if i < 147 then 17 else 17))) else (if i < 151 then (if i < 149 then 17 else (if i < 150 then 17 else 17)) else (if i < 152 then 17 else (if i < 153 then 17 else 17)))) else (if i < 160 then (if i < 157 then (if i < 155 then 17 else (if i < 156 then 17 else 16)) else (if i < 158 then 16 else (if i < 159 then 16 else 16))) else (if i < 163 then (if i < 161 then 16 else (if i < 162 then 16 else 16)) else (if i < 164 then 16 else (if i < 165 then 16 else 16))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then 16 else (if i < 168 then 16 else 15)) else (if i < 170 then 15 else (if i < 171 then 15 else 15))) else (if i < 175 then (if i < 173 then 15 else (if i < 174 then 15 else 15)) else (if i < 176 then 15 else (if i < 177 then 15 else 15)))) else (if i < 184 then (if i < 181 then (if i < 179 then 15 else (if i < 180 then 14 else 14)) else (if i < 182 then 14 else (if i < 183 then 14 else 14))) else (if i < 187 then (if i < 185 then 14 else (if i < 186 then 14 else 14)) else (if i < 188 then 14 else (if i < 189 then 14 else 14)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then 14 else 14) else (if i < 193 then 13 else (if i < 194 then 13 else 13))) else (if i < 198 then (if i < 196 then 13 else (if i < 197 then 13 else 13)) else (if i < 199 then 13 else (if i < 200 then 13 else 13)))) else (if i < 207 then (if i < 204 then (if i < 202 then 13 else (if i < 203 then 13 else 13)) else (if i < 205 then 13 else (if i < 206 then 12 else 12))) else (if i < 210 then (if i < 208 then 12 else (if i < 209 then 12 else 12)) else (if i < 211 then 12 else (if i < 212 then 12 else 12))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then 12 else (if i < 215 then 12 else 12)) else (if i < 217 then 12 else (if i < 218 then 11 else 11))) else (if i < 222 then (if i < 220 then 11 else (if i < 221 then 11 else 11)) else (if i < 223 then 11 else (if i < 224 then 11 else 11)))) else (if i < 231 then (if i < 228 then (if i < 226 then 11 else (if i < 227 then 11 else 11)) else (if i < 229 then 11 else (if i < 230 then 11 else 10))) else (if i < 234 then (if i < 232 then 10 else (if i < 233 then 10 else 10)) else (if i < 235 then 10 else (if i < 236 then 10 else 10)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then 10 else (if i < 239 then 10 else 10)) else (if i < 241 then 10 else (if i < 242 then 10 else 10))) else (if i < 246 then (if i < 244 then 10 else (if i < 245 then 9 else 9)) else (if i < 247 then 9 else (if i < 248 then 9 else 9)))) else (if i < 255 then (if i < 252 then (if i < 250 then 9 else (if i < 251 then 9 else 9)) else (if i < 253 then 9 else (if i < 254 then 9 else 9))) else (if i < 258 then (if i < 256 then 9 else (if i < 257 then 9 else 8)) else (if i < 259 then 8 else (if i < 260 then 8 else 8))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then 8 else (if i < 263 then 8 else 8)) else (if i < 265 then 8 else (if i < 266 then 8 else 8))) else (if i < 270 then (if i < 268 then 8 else (if i < 269 then 8 else 8)) else (if i < 271 then 7 else (if i < 272 then 7 else 7)))) else (if i < 279 then (if i < 276 then (if i < 274 then 7 else (if i < 275 then 7 else 7)) else (if i < 277 then 7 else (if i < 278 then 7 else 7))) else (if i < 282 then (if i < 280 then 7 else (if i < 281 then 7 else 7)) else (if i < 283 then 7 else (if i < 284 then 6 else 6))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then 6 else (if i < 287 then 6 else 6)) else (if i < 289 then 6 else (if i < 290 then 6 else 6))) else (if i < 294 then (if i < 292 then 6 else (if i < 293 then 6 else 6)) else (if i < 295 then 6 else (if i < 296 then 6 else 6)))) else (if i < 303 then (if i < 300 then (if i < 298 then 5 else (if i < 299 then 5 else 5)) else (if i < 301 then 5 else (if i < 302 then 5 else 5))) else (if i < 306 then (if i < 304 then 5 else (if i < 305 then 5 else 5)) else (if i < 307 then 5 else (if i < 308 then 5 else 5))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then 5 else (if i < 311 then 5 else 4)) else (if i < 313 then 4 else (if i < 314 then 4 else 4))) else (if i < 318 then (if i < 316 then 4 else (if i < 317 then 4 else 4)) else (if i < 319 then 4 else (if i < 320 then 4 else 4)))) else (if i < 327 then (if i < 324 then (if i < 322 then 4 else (if i < 323 then 4 else 4)) else (if i < 325 then 3 else (if i < 326 then 3 else 3))) else (if i < 330 then (if i < 328 then 3 else (if i < 329 then 3 else 3)) else (if i < 331 then 3 else (if i < 332 then 3 else 3)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then 3 else (if i < 335 then 3 else 3)) else (if i < 337 then 3 else (if i < 338 then 3 else 3))) else (if i < 342 then (if i < 340 then 2 else (if i < 341 then 2 else 2)) else (if i < 343 then 2 else (if i < 344 then 2 else 2)))) else (if i < 351 then (if i < 348 then (if i < 346 then 2 else (if i < 347 then 2 else 2)) else (if i < 349 then 2 else (if i < 350 then 2 else 2))) else (if i < 354 then (if i < 352 then 2 else (if i < 353 then 1 else 1)) else (if i < 355 then 1 else (if i < 356 then 1 else 1))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then 1 else (if i < 359 then 1 else 1)) else (if i < 361 then 1 else (if i < 362 then 1 else 1))) else (if i < 366 then (if i < 364 then 1 else (if i < 365 then 1 else 1)) else (if i < 367 then 0 else (if i < 368 then 0 else 0)))) else (if i < 375 then (if i < 372 then (if i < 370 then 0 else (if i < 371 then 0 else 0)) else (if i < 373 then 0 else (if i < 374 then 0 else 0))) else (if i < 378 then (if i < 376 then 0 else (if i < 377 then 0 else 0)) else (if i < 379 then 0 else (if i < 380 then 0 else 0))))))))) else 0

def privatePathDepthRow (i : ℕ) : Fin 15 :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 0) else (if i < 3 then 0 else (if i < 4 then 1 else 0))) else (if i < 8 then (if i < 6 then 1 else (if i < 7 then 0 else 1)) else (if i < 9 then 2 else (if i < 10 then 0 else 1)))) else (if i < 17 then (if i < 14 then (if i < 12 then 2 else (if i < 13 then 0 else 1)) else (if i < 15 then 2 else (if i < 16 then 3 else 0))) else (if i < 20 then (if i < 18 then 1 else (if i < 19 then 2 else 3)) else (if i < 21 then 0 else (if i < 22 then 1 else 2))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 3 else (if i < 25 then 4 else 0)) else (if i < 27 then 1 else (if i < 28 then 2 else 3))) else (if i < 32 then (if i < 30 then 4 else (if i < 31 then 0 else 1)) else (if i < 33 then 2 else (if i < 34 then 3 else 4)))) else (if i < 41 then (if i < 38 then (if i < 36 then 5 else (if i < 37 then 0 else 1)) else (if i < 39 then 2 else (if i < 40 then 3 else 4))) else (if i < 44 then (if i < 42 then 5 else (if i < 43 then 0 else 1)) else (if i < 45 then 2 else (if i < 46 then 3 else 4)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then 5 else (if i < 49 then 6 else 0)) else (if i < 51 then 1 else (if i < 52 then 2 else 3))) else (if i < 56 then (if i < 54 then 4 else (if i < 55 then 5 else 6)) else (if i < 57 then 0 else (if i < 58 then 1 else 2)))) else (if i < 65 then (if i < 62 then (if i < 60 then 3 else (if i < 61 then 4 else 5)) else (if i < 63 then 6 else (if i < 64 then 7 else 0))) else (if i < 68 then (if i < 66 then 1 else (if i < 67 then 2 else 3)) else (if i < 69 then 4 else (if i < 70 then 5 else 6))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then 7 else (if i < 73 then 0 else 1)) else (if i < 75 then 2 else (if i < 76 then 3 else 4))) else (if i < 80 then (if i < 78 then 5 else (if i < 79 then 6 else 7)) else (if i < 81 then 8 else (if i < 82 then 0 else 1)))) else (if i < 89 then (if i < 86 then (if i < 84 then 2 else (if i < 85 then 3 else 4)) else (if i < 87 then 5 else (if i < 88 then 6 else 7))) else (if i < 92 then (if i < 90 then 8 else (if i < 91 then 0 else 1)) else (if i < 93 then 2 else (if i < 94 then 3 else 4))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then 5 else 6) else (if i < 98 then 7 else (if i < 99 then 8 else 9))) else (if i < 103 then (if i < 101 then 0 else (if i < 102 then 1 else 2)) else (if i < 104 then 3 else (if i < 105 then 4 else 5)))) else (if i < 112 then (if i < 109 then (if i < 107 then 6 else (if i < 108 then 7 else 8)) else (if i < 110 then 9 else (if i < 111 then 0 else 1))) else (if i < 115 then (if i < 113 then 2 else (if i < 114 then 3 else 4)) else (if i < 116 then 5 else (if i < 117 then 6 else 7))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then 8 else (if i < 120 then 9 else 10)) else (if i < 122 then 0 else (if i < 123 then 1 else 2))) else (if i < 127 then (if i < 125 then 3 else (if i < 126 then 4 else 5)) else (if i < 128 then 6 else (if i < 129 then 7 else 8)))) else (if i < 136 then (if i < 133 then (if i < 131 then 9 else (if i < 132 then 10 else 0)) else (if i < 134 then 1 else (if i < 135 then 2 else 3))) else (if i < 139 then (if i < 137 then 4 else (if i < 138 then 5 else 6)) else (if i < 140 then 7 else (if i < 141 then 8 else 9)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then 10 else (if i < 144 then 11 else 0)) else (if i < 146 then 1 else (if i < 147 then 2 else 3))) else (if i < 151 then (if i < 149 then 4 else (if i < 150 then 5 else 6)) else (if i < 152 then 7 else (if i < 153 then 8 else 9)))) else (if i < 160 then (if i < 157 then (if i < 155 then 10 else (if i < 156 then 11 else 0)) else (if i < 158 then 1 else (if i < 159 then 2 else 3))) else (if i < 163 then (if i < 161 then 4 else (if i < 162 then 5 else 6)) else (if i < 164 then 7 else (if i < 165 then 8 else 9))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then 10 else (if i < 168 then 11 else 0)) else (if i < 170 then 1 else (if i < 171 then 2 else 3))) else (if i < 175 then (if i < 173 then 4 else (if i < 174 then 5 else 6)) else (if i < 176 then 7 else (if i < 177 then 8 else 9)))) else (if i < 184 then (if i < 181 then (if i < 179 then 10 else (if i < 180 then 0 else 1)) else (if i < 182 then 2 else (if i < 183 then 3 else 4))) else (if i < 187 then (if i < 185 then 5 else (if i < 186 then 6 else 7)) else (if i < 188 then 8 else (if i < 189 then 9 else 10)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then 11 else 12) else (if i < 193 then 0 else (if i < 194 then 1 else 2))) else (if i < 198 then (if i < 196 then 3 else (if i < 197 then 4 else 5)) else (if i < 199 then 6 else (if i < 200 then 7 else 8)))) else (if i < 207 then (if i < 204 then (if i < 202 then 9 else (if i < 203 then 10 else 11)) else (if i < 205 then 12 else (if i < 206 then 0 else 1))) else (if i < 210 then (if i < 208 then 2 else (if i < 209 then 3 else 4)) else (if i < 211 then 5 else (if i < 212 then 6 else 7))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then 8 else (if i < 215 then 9 else 10)) else (if i < 217 then 11 else (if i < 218 then 0 else 1))) else (if i < 222 then (if i < 220 then 2 else (if i < 221 then 3 else 4)) else (if i < 223 then 5 else (if i < 224 then 6 else 7)))) else (if i < 231 then (if i < 228 then (if i < 226 then 8 else (if i < 227 then 9 else 10)) else (if i < 229 then 11 else (if i < 230 then 12 else 0))) else (if i < 234 then (if i < 232 then 1 else (if i < 233 then 2 else 3)) else (if i < 235 then 4 else (if i < 236 then 5 else 6)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then 7 else (if i < 239 then 8 else 9)) else (if i < 241 then 10 else (if i < 242 then 11 else 12))) else (if i < 246 then (if i < 244 then 13 else (if i < 245 then 0 else 1)) else (if i < 247 then 2 else (if i < 248 then 3 else 4)))) else (if i < 255 then (if i < 252 then (if i < 250 then 5 else (if i < 251 then 6 else 7)) else (if i < 253 then 8 else (if i < 254 then 9 else 10))) else (if i < 258 then (if i < 256 then 11 else (if i < 257 then 12 else 0)) else (if i < 259 then 1 else (if i < 260 then 2 else 3))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then 4 else (if i < 263 then 5 else 6)) else (if i < 265 then 7 else (if i < 266 then 8 else 9))) else (if i < 270 then (if i < 268 then 10 else (if i < 269 then 11 else 12)) else (if i < 271 then 0 else (if i < 272 then 1 else 2)))) else (if i < 279 then (if i < 276 then (if i < 274 then 3 else (if i < 275 then 4 else 5)) else (if i < 277 then 6 else (if i < 278 then 7 else 8))) else (if i < 282 then (if i < 280 then 9 else (if i < 281 then 10 else 11)) else (if i < 283 then 12 else (if i < 284 then 0 else 1))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then 2 else (if i < 287 then 3 else 4)) else (if i < 289 then 5 else (if i < 290 then 6 else 7))) else (if i < 294 then (if i < 292 then 8 else (if i < 293 then 9 else 10)) else (if i < 295 then 11 else (if i < 296 then 12 else 13)))) else (if i < 303 then (if i < 300 then (if i < 298 then 0 else (if i < 299 then 1 else 2)) else (if i < 301 then 3 else (if i < 302 then 4 else 5))) else (if i < 306 then (if i < 304 then 6 else (if i < 305 then 7 else 8)) else (if i < 307 then 9 else (if i < 308 then 10 else 11))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then 12 else (if i < 311 then 13 else 0)) else (if i < 313 then 1 else (if i < 314 then 2 else 3))) else (if i < 318 then (if i < 316 then 4 else (if i < 317 then 5 else 6)) else (if i < 319 then 7 else (if i < 320 then 8 else 9)))) else (if i < 327 then (if i < 324 then (if i < 322 then 10 else (if i < 323 then 11 else 12)) else (if i < 325 then 0 else (if i < 326 then 1 else 2))) else (if i < 330 then (if i < 328 then 3 else (if i < 329 then 4 else 5)) else (if i < 331 then 6 else (if i < 332 then 7 else 8)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then 9 else (if i < 335 then 10 else 11)) else (if i < 337 then 12 else (if i < 338 then 13 else 14))) else (if i < 342 then (if i < 340 then 0 else (if i < 341 then 1 else 2)) else (if i < 343 then 3 else (if i < 344 then 4 else 5)))) else (if i < 351 then (if i < 348 then (if i < 346 then 6 else (if i < 347 then 7 else 8)) else (if i < 349 then 9 else (if i < 350 then 10 else 11))) else (if i < 354 then (if i < 352 then 12 else (if i < 353 then 0 else 1)) else (if i < 355 then 2 else (if i < 356 then 3 else 4))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then 5 else (if i < 359 then 6 else 7)) else (if i < 361 then 8 else (if i < 362 then 9 else 10))) else (if i < 366 then (if i < 364 then 11 else (if i < 365 then 12 else 13)) else (if i < 367 then 0 else (if i < 368 then 1 else 2)))) else (if i < 375 then (if i < 372 then (if i < 370 then 3 else (if i < 371 then 4 else 5)) else (if i < 373 then 6 else (if i < 374 then 7 else 8))) else (if i < 378 then (if i < 376 then 9 else (if i < 377 then 10 else 11)) else (if i < 379 then 12 else (if i < 380 then 13 else 14))))))))) else 0

/-- Forty-two length-24 chains and the searched ternary DAG.
Slot `2` holds the exclusive kid of each hash node. -/
def kid : Fin 381 → Fin 3 → Kid := fun j => kidRow j.val

/-- The three block tops, in root-slot order. -/
def top : Fin 3 → Fin 381 := ![351, 365, 380]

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
  | hc (b : Fin 1) (j : Fin 381)
  | hh (b : Fin 1) (j : Fin 381)
  | hv (b : Fin 1) (j : Fin 381)
  | rc
  | rh
  deriving DecidableEq, Fintype

/-- Number of graph nodes. -/
def nodeCount : ℕ := 4211

namespace Name

/-- A compact topological numbering. -/
def idx : Name → ℕ
  | src b k => 42 * b + k
  | ci b k t => 42 + 126 * t + 42 * b + k
  | ch b k t => 84 + 126 * t + 42 * b + k
  | cv b k t => 126 + 126 * t + 42 * b + k
  | hc b j => 3066 + 1143 * b + 3 * j
  | hh b j => 3067 + 1143 * b + 3 * j
  | hv b j => 3068 + 1143 * b + 3 * j
  | rc => 4209
  | rh => 4210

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
  | rc => 16 + 129 * 3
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

theorem hc_len_ne (b : Fin 1) (j : Fin 381) : (Name.hc b j).len ≠ 129 := by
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
def keygenCost : ℕ := 42 * 24 + 381 + 1

theorem keygenCost_eq : keygenCost = 1390 := by norm_num [keygenCost]

theorem sum_name_cost : (∑ n : Name, n.cost) = keygenCost := by decide +kernel

/-! ## Needed kids and shapes -/

/-- The graph name holding a kid's 129-bit value in block `b`. -/
def Kid.name (b : Fin 1) : Kid → Name
  | .c k => .cv b k 23
  | .h j => .hv b j

def privateOwner : Kid → Option (Fin 381)
  | .c k => privateOwnerCRow k.val
  | .h j => privateOwnerHRow j.val

def kidOrdered (j : Fin 381) (i : Fin 3) : Bool :=
  match kid j i with
  | .c _ => true
  | .h k => decide (k < j)

theorem kid_ordered (j : Fin 381) (i : Fin 3) : kidOrdered j i = true := by
  revert j i
  decide +kernel

theorem kid_h_lt {j j' : Fin 381} {i : Fin 3} (h : kid j i = .h j') : j' < j := by
  have hh := kid_ordered j i
  simpa only [kidOrdered, h, decide_eq_true_eq] using hh

theorem owner_private (j : Fin 381) : privateOwner (kid j 2) = some j := by
  revert j
  decide +kernel

def ownerFits (e : Fin 381) (i : Fin 3) : Bool :=
  match privateOwner (kid e i) with
  | none => true
  | some j => decide (e = j)

theorem owner_kid (e : Fin 381) (i : Fin 3) : ownerFits e i = true := by
  revert e i
  decide +kernel

theorem kid_eq_kid_excl_iff (e j : Fin 381) (i : Fin 3) :
    kid e i = kid j 2 ↔ e = j ∧ kid j i = kid j 2 := by
  constructor
  · intro h
    have hp : privateOwner (kid e i) = some j := by rw [h, owner_private]
    have he := owner_kid e i
    simp only [ownerFits, hp, decide_eq_true_eq] at he
    exact ⟨he, by simpa only [he] using h⟩
  · rintro ⟨rfl, h⟩
    exact h

def kidIsTop : Kid → Bool
  | .c _ => false
  | .h j => kidIsTopRow j.val

theorem top_flag (s : Fin 3) : kidIsTop (.h (top s)) = true := by
  revert s
  decide +kernel

theorem input_not_top (j : Fin 381) (i : Fin 3) : kidIsTop (kid j i) = false := by
  revert j i
  decide +kernel

theorem kid_ne_top (j : Fin 381) (i : Fin 3) (s : Fin 3) : kid j i ≠ .h (top s) := by
  intro h
  have hn := input_not_top j i
  rw [h, top_flag] at hn
  contradiction


/-- A kid is needed when it is a block top or an input of an expanded node. -/
def Needed (E : Finset (Fin 381)) (x : Kid) : Prop :=
  (∃ s, x = .h (top s)) ∨ ∃ e ∈ E, ∃ i, kid e i = x

theorem needed_kid {E : Finset (Fin 381)} {e : Fin 381} (he : e ∈ E) (i : Fin 3) :
    Needed E (kid e i) :=
  Or.inr ⟨e, he, i, rfl⟩

/-- Binding rule: the exclusive kid of `j` is needed exactly when `j` is
expanded. -/
theorem needed_kid_excl_iff (E : Finset (Fin 381)) (j : Fin 381) :
    Needed E (kid j 2) ↔ j ∈ E := by
  constructor
  · rintro (⟨s, h⟩ | ⟨e, he, i, hi⟩)
    · exact absurd h (kid_ne_top j 2 s)
    · obtain ⟨rfl, -⟩ := (kid_eq_kid_excl_iff e j i).1 hi
      exact he
  · intro h
    exact needed_kid h _

def topSet : Finset (Fin 381) := {351, 365, 380}

theorem mem_topSet (j : Fin 381) : j ∈ topSet ↔ ∃ s, top s = j := by
  revert j
  decide

/-- Hash kids of each node, as literal finsets for cheap kernel evaluation. -/
def kidsH : Fin 381 → Finset (Fin 381) := fun j => kidsHRow j.val

/-- Chain kids of each node. -/
def kidsC : Fin 381 → Finset (Fin 42) := fun j => kidsCRow j.val

def hashKidSet : Kid → Finset (Fin 381)
  | .c _ => ∅
  | .h j => {j}

def chainKidSet : Kid → Finset (Fin 42)
  | .c k => {k}
  | .h _ => ∅

theorem hashKidSet_mem (x : Kid) (j : Fin 381) : j ∈ hashKidSet x ↔ x = .h j := by
  cases x <;> simp [hashKidSet, eq_comm]

theorem chainKidSet_mem (x : Kid) (k : Fin 42) : k ∈ chainKidSet x ↔ x = .c k := by
  cases x <;> simp [chainKidSet, eq_comm]

theorem kidsH_eq (e : Fin 381) :
    kidsH e = Finset.univ.biUnion fun i : Fin 3 => hashKidSet (kid e i) := by
  revert e
  decide +kernel

theorem kidsC_eq (e : Fin 381) :
    kidsC e = Finset.univ.biUnion fun i : Fin 3 => chainKidSet (kid e i) := by
  revert e
  decide +kernel

theorem mem_kidsH (e j : Fin 381) : j ∈ kidsH e ↔ ∃ i, kid e i = .h j := by
  rw [kidsH_eq]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hashKidSet_mem]

theorem mem_kidsC (e : Fin 381) (k : Fin 42) : k ∈ kidsC e ↔ ∃ i, kid e i = .c k := by
  rw [kidsC_eq]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, chainKidSet_mem]


theorem kidsH_lt (e j : Fin 381) (h : j ∈ kidsH e) : j < e := by
  obtain ⟨i, hi⟩ := (mem_kidsH e j).1 h
  exact kid_h_lt hi

def neededH (E : Finset (Fin 381)) : Finset (Fin 381) := topSet ∪ E.biUnion kidsH

def neededC (E : Finset (Fin 381)) : Finset (Fin 42) := E.biUnion kidsC

@[simp] theorem mem_neededH (E : Finset (Fin 381)) (j : Fin 381) :
    j ∈ neededH E ↔ Needed E (.h j) := by
  simp only [neededH, Finset.mem_union, mem_topSet, Finset.mem_biUnion, mem_kidsH, Needed,
    Kid.h.injEq]
  constructor
  · rintro (⟨s, rfl⟩ | h)
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr h
  · rintro (⟨s, rfl⟩ | h)
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr h

@[simp] theorem mem_neededC (E : Finset (Fin 381)) (k : Fin 42) :
    k ∈ neededC E ↔ Needed E (.c k) := by
  simp only [neededC, Finset.mem_biUnion, mem_kidsC, Needed, reduceCtorEq, exists_false,
    false_or]

theorem top_mem_neededH (E : Finset (Fin 381)) (s : Fin 3) : top s ∈ neededH E :=
  (mem_neededH E _).2 (Or.inl ⟨s, rfl⟩)

/-- Every expanded node is needed. -/
def ShapeValid (E : Finset (Fin 381)) : Prop := E ⊆ neededH E

instance : DecidablePred ShapeValid := by
  intro E
  unfold ShapeValid
  infer_instance

def validShapes : Finset (Finset (Fin 381)) := Finset.univ.filter ShapeValid

attribute [irreducible] validShapes

theorem mem_validShapes (E : Finset (Fin 381)) : E ∈ validShapes ↔ ShapeValid E := by
  rw [validShapes, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- Disclosed words of a block shape: needed unexpanded hash values plus one
value per needed chain. -/
def shapeWords (E : Finset (Fin 381)) : ℕ := (neededH E \ E).card + (neededC E).card

/-! ## Top-down shape recursion

`dfs a u g n need needC` handles hash nodes `n-1, …, 0`.  A node is needed
when its bit is set in `need`; a needed node is either kept (weight `u`, one
disclosed word) or expanded (weight `a`), which marks its kids as needed.  At
the bottom each needed chain gets weight `g`.  Kids have smaller indices, so a
node's neededness is fixed once the nodes above it are decided. -/

def khMask (i : ℕ) : ℕ :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 1) else (if i < 3 then 0 else (if i < 4 then 7 else 1))) else (if i < 8 then (if i < 6 then 26 else (if i < 7 then 0 else 67)) else (if i < 9 then 168 else (if i < 10 then 1 else 522)))) else (if i < 17 then (if i < 14 then (if i < 12 then 1312 else (if i < 13 then 2 else 4097)) else (if i < 15 then 8232 else (if i < 16 then 18688 else 8))) else (if i < 20 then (if i < 18 then 65539 else (if i < 19 then 131360 else 296960)) else (if i < 21 then 1 else (if i < 22 then 1048578 else 2097192))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 4196608 else (if i < 25 then 8945664 else 1)) else (if i < 27 then 33554442 else (if i < 28 then 67109152 else 134252544))) else (if i < 32 then (if i < 30 then 285736960 else (if i < 31 then 0 else 1073741827)) else (if i < 33 then 2147483688 else (if i < 34 then 4294969600 else 8590491648)))) else (if i < 41 then (if i < 38 then (if i < 36 then 17733517312 else (if i < 37 then 1 else 68719476746)) else (if i < 39 then 137438988288 else (if i < 40 then 274877907232 else 549773115392))) else (if i < 44 then (if i < 42 then 1134408237056 else (if i < 43 then 0 else 4398046511144)) else (if i < 45 then 8796093022211 else (if i < 46 then 17592186046720 else 35184372645888)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then 70369297825792 else (if i < 49 then 142970871349248 else 1)) else (if i < 51 then 562949953421322 else (if i < 52 then 1125899906842912 else 2251799830986752))) else (if i < 56 then (if i < 54 then 4503599627405312 else (if i < 55 then 9007234151350272 else 18298072509448192)) else (if i < 57 then 0 else (if i < 58 then 72057594037927939 else 144115188075858176)))) else (if i < 65 then (if i < 62 then (if i < 60 then 288230376151711784 else (if i < 61 then 576460752303980544 else 1152921505160495104)) else (if i < 63 then 2305845242596687872 else (if i < 64 then 4647996290423062528 else 1))) else (if i < 68 then (if i < 66 then 18446744073709551904 else (if i < 67 then 36893488147419103242 else 73786976294838241280)) else (if i < 69 then 147573952589693714432 else (if i < 70 then 295147905214249435136 else 590296094032705617920))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then 1189851021551285043200 else (if i < 73 then 0 else 4722366482869645213706)) else (if i < 75 then 9444732965739290427425 else (if i < 76 then 18889465931478580857088 else 37778931862957162266624))) else (if i < 80 then (if i < 78 then 75557863728147706413056 else (if i < 79 then 151115727451829200486400 else 302231491213929289351168)) else (if i < 81 then 606833316420786264735744 else (if i < 82 then 1 else 2417851639229258349412640)))) else (if i < 89 then (if i < 86 then (if i < 84 then 4835703278458516698859520 else (if i < 85 then 9671406556917033397649418 else 19342813113834101691908096)) else (if i < 87 then 38685626227668133607899136 else (if i < 88 then 77371252455619941181161472 else 154742514170073368236130304))) else (if i < 92 then (if i < 90 then 310696296824201132722094080 else (if i < 91 then 0 else 1237940039285380274899124227)) else (if i < 93 then 2475880078570760549798248488 else (if i < 94 then 4951760157141521099597053952 else 9903520314283044398233026560))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then 19807040628566084398385989888 else 39614081257132168831668584448) else (if i < 98 then 79228162514300647865539624960 else (if i < 99 then 158456327398935288658765283328 else 317532829002519655140800069632))) else (if i < 103 then (if i < 101 then 1 else (if i < 102 then 1267650600228229401496703205664 else 2535301200456458802993406410762)) else (if i < 104 then 5070602400912917605986812856320 else (if i < 105 then 10141204801825835211973642944512 else 20282409603651670423982147895296)))) else (if i < 112 then (if i < 109 then (if i < 107 then 40564819207303341131568502538240 else (if i < 108 then 81129638414615941096622878883840 else 162259278040500366247642007601152)) else (if i < 110 then 325152997928560484174041821741056 else (if i < 111 then 0 else 1298074214633706907132624082305064))) else (if i < 115 then (if i < 113 then 2596148429267413814265248164610051 else (if i < 114 then 5192296858534827628530496329222400 else 10384593717069655257060993212088320)) else (if i < 116 then 20769187434139310514121985317437440 else (if i < 117 then 41538374868280991434857442311143424 else 83076749736557242056490174650515456))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then 166153499473114484149286154530717696 else (if i < 120 then 332306999566407913688256531694354432 else 665263668825074904020170590532927488)) else (if i < 122 then 33024 else (if i < 123 then 2658455991569831745807614120560691232 else 5316911983139663491615228241121378305))) else (if i < 127 then (if i < 125 then 10633823966279326983230456482242756618 else (if i < 126 then 21267647932558653966460912999382122496 else 42535295865117307932921825928988327936)) else (if i < 128 then 85070591730234615865843935531942019072 else (if i < 129 then 170141183460469231740946704549757845504 else 340282366920939674750377463495765524480)))) else (if i < 136 then (if i < 133 then (if i < 131 then 680564734476321197060506605749337587712 else (if i < 132 then 1362459344716646086579855803099394342912 else 0)) else (if i < 134 then 5444517870735015415413993718908291383299 else (if i < 135 then 10889035741470030830827987437816582768896 else 21778071482940061661655974875633702404128))) else (if i < 139 then (if i < 137 then 43556142965880123323311949751266347843592 else (if i < 138 then 87112285931760246646623935812804657807360 else 174224571863520493293247799005065324822528)) else (if i < 140 then 348449143727040986586495598012364031524864 else (if i < 141 then 696898287454082593351936658325027921330176 else 1393796574908163946348352798653994271506432)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then 2787593150465998825308932352348105581002752 else (if i < 144 then 5577909887796019078007509468828604802531328 else 32770)) else (if i < 146 then 22300745198530623141535718272648361505980417 else (if i < 147 then 44601490397061246283071436545296723011961120 else 89202980794122492566142873090593446041223168))) else (if i < 151 then (if i < 149 then 178405961588244985132285746181186892047845384 else (if i < 150 then 356811923176489970264571492362657458095652864 else 713623846352979940529142984724747603087982592)) else (if i < 152 then 1427247692705959881058285978708895970256486400 else (if i < 153 then 2854495385411919762117783225901846336762806272 else 5708990770823840158677414011555371431332151296)))) else (if i < 160 then (if i < 157 then (if i < 155 then 11417981542977556081358520481953334463383470080 else (if i < 156 then 22847116178153558776011051077325105817022627840 else 1)) else (if i < 158 then 91343852333181432387730302044767688728495786240 else (if i < 159 then 182687704666362864775460604089535377457545216000 else 365375409332725729550921208179070754913983135784))) else (if i < 163 then (if i < 161 then 730750818665451459101842416358177820099961946112 else (if i < 162 then 1461501637330902918203684832716283019655933100032 else 2923003274661805836407369665432566041545248079872)) else (if i < 164 then 5846006549323611672814739333235538692095407554560 else (if i < 165 then 11692013098647223345630098840675726462014084612096 else 23384026197294447340929889940428096581555313442816))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then 46768052397312481545881207270500957295504267411456 else (if i < 168 then 93581787865716976746541265212723633426524683632640 else 258)) else (if i < 170 then 374144419156711147060143317175368453031918731036672 else (if i < 171 then 748288838313422294120286634350736906063837479305216 else 1496577676626844588240573268701473812127709820616704))) else (if i < 175 then (if i < 173 then 2993155353253689176481146537402947624539023847981056 else (if i < 174 then 5986310706507378352962293076014821104154125889699840 else 11972621413014756705924586149614160903634871069442048)) else (if i < 176 then 23945242826029513411849806743493714751433684585283584 else (if i < 177 then 47890485652059028153575377490679888345458969889734656 else 95780971315271148505597368275369890109354830035156992)))) else (if i < 184 then (if i < 181 then (if i < 179 then 191749060489740629459039643917527354562702713886343168 else (if i < 180 then 0 else 766247770432944429179173513575154591809369561091801091)) else (if i < 182 then 1532495540865888858358347027150309183618739122183602216 else (if i < 183 then 3064991081731777716716694054300618367237478244367206656 else 6129982163463555433433388108601239104881569960411791360))) else (if i < 187 then (if i < 185 then 12259964326927110866866776217202473468949912978022465536 else (if i < 186 then 24519928653854221733733552434404946937936136226933309440 else 49039857307708443467467104868809893875799654143258263552)) else (if i < 188 then 98079714615416886934934859408552404719167570880143294464 else (if i < 189 then 196159429230833773869868419475859754448660912406125346816 else 392318858461667550463325002313771774586297881793428193280)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then 784637716969018172018663659406394220894314599103005196288 else 1569658744804096241529110472630362769005720061855920029696) else (if i < 193 then 557056 else (if i < 194 then 6277101735386680763835789423207666416102355444464034512906 else 12554203470773361527671578846415332832204710888928069026080))) else (if i < 198 then (if i < 196 then 25108406941546723055343157692830665664418681178690011791360 else (if i < 197 then 50216813883093446110686315385661331328818843555712292882432 else 100433627766186892221372630771322662657637687111459448815616)) else (if i < 199 then 200867255532373784442745261542645325315275374506523104378880 else (if i < 200 then 401734511064747568885490523085925094900684505836584009990144 else 803469022129495137770981046170581302472388499747460414963712)))) else (if i < 207 then (if i < 204 then (if i < 202 then 1606938044258990275541963422218195494754929351156165156798464 else (if i < 203 then 3213876088517980562237019042883004283519972120749220569284608 else 6427752177223078983672370533610915933827518585491494954598400)) else (if i < 205 then 12858643288063500761189829223027661440962971032669355245568000 else (if i < 206 then 2304 else 51422017416287688817342786954917203280710495801049370729644072))) else (if i < 210 then (if i < 208 then 102844034832575377634685573909834406561420991602098742012936192 else (if i < 209 then 205688069665150755269371147819668813122841983204199716301570048 else 411376139330301510538742295639337626245683966444705237832826880)) else (if i < 211 then 822752278660603021077484591278675252491370303223403403351687168 else (if i < 212 then 1645504557321206042154969182557350505602914811095884629972877312 else 3291009114642412084309938365115350680898088698835426787089973248))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then 6582018229284824214302953269419383525366862344054487998395318272 else (if i < 215 then 13164036458569648337239756184046967403154510504969305421214908416 else 26328072917522607631905557491080724908169938830268478553489145856)) else (if i < 217 then 52681859981537604886708067153207386364921110999352802544537567232 else (if i < 218 then 34816 else 210624583337114373395836055367340864637790190801098222508621955082))) else (if i < 222 then (if i < 220 then 421249166674228746791672110734681729275580381602196728691243876352 else (if i < 221 then 842498333348457493583344221469363458551160763204392890069384429568 else 1684996666696914987166688442938726917102321526408785780068992942080)) else (if i < 223 then 3369993333393829974333376885877453834204643052826830960971825020928 else (if i < 224 then 6739986666787659948666753771754907669043730375768900511161703727104 else 13479973333575319897333507543509815336818573422557289096615802437632)))) else (if i < 231 then (if i < 228 then (if i < 226 then 26959946667150639794667015087020960550670036655266929854475931746304 else (if i < 227 then 53919893334301279589334041327134119547953367320647278145842119180288 else 107839786668602559365785941852600686940814101428868900284738054389760)) else (if i < 229 then 215679573340344052348914677550289529687457776165671662255841445150720 else (if i < 230 then 431464484677087502045214568091391238669114846211297609333597439787008 else 536870912))) else (if i < 234 then (if i < 232 then 1725436586697640946858688965569256363112777243042596638790631055951872 else (if i < 233 then 3450873173395281893717377931138512726225554486085193277581262111899688 else 6901746346790563787434755862277025452451108972170386555164757606793216)) else (if i < 235 then 13803492693581127574869511724554050904902217944340773110325048448155648 else (if i < 236 then 27606985387162255149739023449108101809804435888681546256960368890871808 else 55213970774324510299478046898216203619608872397542037903604960414662656)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then 110427941548649020598956093796432407239217743554728555289213859258171392 else (if i < 239 then 220855883097298041197912187592864814479085158042069337333467835554332672 else 441711766194596082395824375185732352545034337511528319431068064749191168)) else (if i < 241 then 883423532389192164791648796054535797103723453873728360580971645647192064 else (if i < 242 then 1766847064778384329966608458168969085990600725321783938252806941204021248 else 3533694129582482806425606539234890343027137999224801215321459319967318016))) else (if i < 246 then (if i < 244 then 7068251082719177807363806045372486375161924295019092531354931375009431552 else (if i < 245 then 34896609280 else 28269553036454149273332760011886696253239742350009903329945699220681916456)) else (if i < 247 then 56539106072908298546665520023773392506479484700019806659891398441364389888 else (if i < 248 then 113078212145816597093331040047546785012958969400039613329042197716601405440 else 226156424291633194186662080095093570025917938800079226639565877439455297536)))) else (if i < 255 then (if i < 252 then (if i < 250 then 452312848583266388373324160190187140053165105595944578077854609220365713408 else (if i < 251 then 904625697166532776746648320380374280103672404237424225772899182808685084672 else 1809251394333065553493296640760748560207343511035078083250282141009443815424)) else (if i < 253 then 3618502788666131106986593281521508273509545221480346101799182683882183983104 else (if i < 254 then 7237005577332262213973186750160875745351538287868058991172709360818183995392 else 14474011154664524431085307117664545335791232381565691290279280408001704361984))) else (if i < 258 then (if i < 256 then 28948022309434386858570011582714303662394644057330676460512845637917958209536 else (if i < 257 then 57910180257894618135242632313694380059389793760383908492692084248882433753088 else 553648128)) else (if i < 259 then 231584178474632390847141970017375815706539969331281128078915168015826259836928 else (if i < 260 then 463168356949264781694283940034751631413079938662562256157830372341924514234368 else 926336713898529563388567880069503262826159877325124512318031078676776714502144))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then 1852673427797059126777135760139006525652319754650249024631321344128843457232896 else (if i < 263 then 3705346855594118253554271520278013051307363097463861341886222588919734574514176 else 7410693711188236507108543040556026102609279018600996718704230838811206921224192)) else (if i < 265 then 14821387422376473014217086081112052205218558037851663129667538321279940986667008 else (if i < 266 then 29642774844752946028434172162224150093513655264385489830020023026194306188705792 else 59285549689505892056868344707759166246924802311924797234367263143252262287048704))) else (if i < 270 then (if i < 268 then 118571099379011784139450835907907955390801775669786143049967865102349962133372928 else (if i < 269 then 237142198758886391833113866328408877684309240447220582669425830916712659341541376 else 474400203740060970877444962246974364418195253795000565874609386653269702475776000)) else (if i < 271 then 40 else (if i < 272 then 1897137590064188545819787018382342682267975428761855001222473056385648750917320704 else 3794275180128377091639574036764685364535950857523710002446157399774153496038735872)))) else (if i < 279 then (if i < 276 then (if i < 274 then 7588550360256754183279148073529370729071901715047420004889892225542878538082811904 else (if i < 275 then 15177100720513508366558296147058741458143803430094840009779784460344590562039431168 else 30354201441027016733116592294117482916287606860189680654003839035927770342132547584)) else (if i < 277 then 60708402882054033466233184588234965832575213721709237072011370530698132284984262656 else (if i < 278 then 121416805764108066932466369176470118783031931962922966343762014315291878148938924032 else 242833611528216133864932738352939863330312007976375640835555026783496219285549744128))) else (if i < 282 then (if i < 280 then 485667223056432267729865479844813718239158563895519178673573887781808478313865281536 else (if i < 281 then 971334446112864535565068956089024783863530118603217651546441655517901778542280048640 else 1942668892239864710155982330280658715992832971806940948815438882702196530131077431296)) else (if i < 283 then 3886286469038579473428029130727213993313855519088644635644800095463585402681556992000 else (if i < 284 then 40 else 15541351137805832567355695254588151253139254712417116170014499277911234281641685286912))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then 31082702275611665134711390509176302506278509424834232340028998555822468565516718964736 else (if i < 287 then 62165404551223330269422781018352605012557018852392052843421289735224837793081097977856 else 124330809102446660538845562036705210025114037699336929360115994223289910563405339557888)) else (if i < 289 then 248661618204893321077691124073410420050228075398673858720231988448950155119738365149184 else (if i < 290 then 497323236409786642155382248146820840100456150797347718090134909510127065279593768288256 else 994646472819573284310764496293641680200912301594695434880928573965264456329833375334400))) else (if i < 294 then (if i < 292 then 1989292945639146568621528992587283743712782029239961032878684353737618119250873413533696 else (if i < 293 then 3978585891278293137243057985174566720803694889455320929505217251064157496268812005146624 else 7957171782556586274486115996063280700618836161810874851217629103853851030447451390607360)) else (if i < 295 then 15914343565113172549835055546338755913830639226327438810083554777197802772907637856010240 else (if i < 296 then 31828687130342151321958298303894741417817887502231650520726510090153330365659659504713728 else 63665145884590388144266878520313870799656298063404430771391896903199899427569450912579584)))) else (if i < 303 then (if i < 300 then (if i < 298 then 127314748520905380391777855525586135065716774604121015664758778084648831235208544153239552 else (if i < 299 then 254629497041810760783555711051172270131433549208242031329517556169297662470417123169533952 else 509258994083621521567974140395693360736296442899268690840591500960116623260229492073824256)) else (if i < 301 then 1018517988167243043134222844204689080525734196832968125318070224677190659141069186965438464 else (if i < 302 then 2037035976334486086268445688409378161051468393665936250636140449354381299763620380183363584 else 4074071952668972172536891376818756322102936787331872501272281533153032733284064298167959552))) else (if i < 306 then (if i < 304 then 8148143905337944345073782753637512644205873574663745002544561797418736486056202888730902528 else (if i < 305 then 16296287810675888690147565507275025288411747149327490006419000627727283124464067021788676096 else 32592575621351777380295131014550050576823494298666133105036447868748576362346570933833039872)) else (if i < 307 then 65185151242703554760590262029100101153647175715191464542520740644863940299037134921482108928 else (if i < 308 then 130370302485407109521180524058200205446227968773176774173197287119301188531935956208300589056 else 260740604970814219042361048221738407291853284931566539158573868437896257018156734331150663680))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then 521481209942577122671843427821906126309352088807521521147217548175896888725191029054089723904 else (if i < 311 then 1042962427653932445086495252661676320389093824132530064660881866251697816099418383997074407424 else 36310271995674624)) else (if i < 313 then 4171849679533027504677776769862406473833407270227837441302815640278393080860775879030222094336 else (if i < 314 then 8343699359066055009355553539724812947666814540455674882605631280555545803830627150760578646016 else 16687398718132110018711107079449625895333629080911349765211262561111091610031660910526068686848))) else (if i < 318 then (if i < 316 then 33374797436264220037422214158899251790667258161822699533146113285585475838902409260623208644608 else (if i < 317 then 66749594872528440074844428317798503581334516323645399060845050894115299047612585455277957971968 else 133499189745056880149688856635597007162669415958248224172260263605717179026270165577175041835008)) else (if i < 319 then 266998379490113760299377713271194014325338065294627279319919390959282901641461588921415261749248 else (if i < 320 then 533996758980227520598755426542388054364823389600700941540071774125760405008459215752657903812608 else 1067993517960455041197510853947599662941841291794368785785832655899817379507019143518050882420736)))) else (if i < 327 then (if i < 324 then (if i < 322 then 2135987035920910082510827930183386537100912173745346621148438212359035294771763106880485557534720 else (if i < 323 then 4271974071849591788927741360717054986726212311511216301238006154656947312436764910011103018221568 else 8546034195838155364237806104840995187233869858778499602629833503867795874222351092087524283121664)) else (if i < 325 then 281474976710656 else (if i < 326 then 34175792574734561318320347298712833833643272357706444319152665725155515612490248800369592414240768 else 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734821678579712))) else (if i < 330 then (if i < 328 then 136703170298938245273281403329627853561647726097205783219958789520493237454912660174319183921676288 else (if i < 329 then 273406340597876490546562778389702670669146178861651554553221325801244124901133277405795211125194752 else 546812681195752981093125556779405341338292357723303109106442651602488249799843990065279128129503232)) else (if i < 331 then 1093625362391505962186251113558810682676584715446606218212885303204977134043958095369147474312691712 else (if i < 332 then 2187250724783011924372502227117621365353169430893212436425770607739830032091608649580886549344550912 else 4374501449566023848745004454235242730706338861786424872862694307678106677477227412580209988944789504)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then 8749002899132047697490008908470485461412677723573036863584586947804058262321242399504413031705608192 else (if i < 335 then 17498005798264095394980017816940970922825358586079691069963018983763922354215792732870512428747587584 else 34996011596528190789960035633881941950988713571556729525139028779707138907725465420025846772044660736)) else (if i < 337 then 69992023193056381580868755854885215280406738868758977994666500389484089115555305528929253935877718016 else (if i < 338 then 139984046386112770930515711438444913778743819691714651845359459646976633344631219340241379465837412352 else 279968094858277680834714942790335697551934510206100543751021479287546562814491217961501682334886264832))) else (if i < 342 then (if i < 340 then 618970019642690137449562112 else (if i < 341 then 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438748869186551808 else 2239744742177804210557442280568444278121645497234649534899989100963791871180160947751284106743284498432)) else (if i < 343 then 4479489484355608421114884561136888556243290994469299069799978204651171905723614514341655653057640267776 else (if i < 344 then 8958978968711216842229769122273777112486581988938598139599956403855168134391576398491078240146821218304 else 17917957937422433684459538244547554224973163977877196279245595884249524950946723481928540114717857808384)))) else (if i < 351 then (if i < 348 then (if i < 346 then 35835915874844867368919076489095108449946327955754775869357251665990833055711021291074171093085625253888 else (if i < 347 then 71671831749689734737838152978190216899892681625656044128337400284152712047970623815487158031608809783296 else 143343663499379469475676305956380434662608917463506600849641703273994531744237817121075028075952694362112)) else (if i < 349 then 286687326998758938951352612028567091613405046144242791855892456124761964047876169999874875996289181417472 else (if i < 350 then 573374653997517877910476847963219683577092004812873547732307971190653658034629062892988448242710265987072 else 1146749307997121807959925482308762750561069223407192331220682942535128510623159375134798168550738778652672))) else (if i < 354 then (if i < 352 then 2294058569263512250030740915032402701222512317364225964974535996238496686634037654551488172667140283826176 else (if i < 353 then 16777216 else 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074248750774741893120)) else (if i < 355 then 18347988927920572092886567162416695526372519913346248989900710715095383008707878464562518831494477169819648 else (if i < 356 then 36695977855841144185773134324833391052745039826692497979801421430190766018065427861737264418029071377629184 else 73391955711682288371546268649666782105490079653384995959602842860381532034831514478419539161828788594016256))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then 146783911423364576743092537299333564210980159306769991919205685720765787657826391009104767299714558365532160 else (if i < 359 then 293567822846729153486185074598667128421960318639250992546555215861347894216049968644085481834944953996804096 else 587135645693458306972370149197334256843920637227083106227690481895360340764079908564283823157758772023132160)) else (if i < 361 then 1174271291386916613944740298394668513687841274454159935736956443192155082720421050178014479323585091427368960 else (if i < 362 then 2348542582773833227889480596789337027376545372513960359737907013933021336966597150980315697253275272870887424 else 4697085165547666455778961193578789860975378932239137949065970636915619446833753702496389119326394929534468096))) else (if i < 366 then (if i < 364 then 9394170331095332911557930158781485807451108146390800286095961796890180023397446281715671477349039990972088320 else (if i < 365 then 18788340662190667909167999289349353938285623177995382017427679660780513867989446464680691775970145300190855168 else 37576681884334605086970109468649122753771346729861313876157892491672195975644280648265665443775856263108231168)) else (if i < 367 then 2199023255552 else (if i < 368 then 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994060615680 else 300613450595050653169853516389035139504087366260264943450533244356122757936928816764686479614361954190584971264)))) else (if i < 375 then (if i < 372 then (if i < 370 then 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586537098248171028480 else (if i < 371 then 1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413889543408189424028090368 else 2404907604760405225358828131112281116032698930082119547604265954848982041717359046107447953291465456671325683712)) else (if i < 373 then 4809815209520810450717656262224562232065397860164239095208531909697964083436047969246547781418363677181724327936 else (if i < 374 then 9619630419041620901435312524449124464130795720328478190417063819441611243408626165932747016265532776163806543872 else 19239260838083241802870625048898248928261591440656956380834510949749282384309035485683068359748156415977522724864))) else (if i < 378 then (if i < 376 then 38478521676166483605741250097796497856523182881313938475815514289121461720789116907914717952835128677392604725248 else (if i < 377 then 76957043352332967211482500195592995713046366625451431163825541171209826147267341464126005395770969367520284246016 else 153914086704665934422965000391185991541898955539090073544880672499028701871307583487652546549266758579424361185280)) else (if i < 379 then 307828173409331868845930000790143606989883411428462059614149309018580462683744896914181815991772213408980625522688 else (if i < 380 then 615656346818663737693946053719259000362090206263809333009743853793227925521310988382264881332365698883279497723904 else 1231312693637887428657160741549407951139057612627992536569329010119625962210861642152248666946623233332221721968640))))))))) else 0

def kcMask (i : ℕ) : ℕ :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 3298534883328 else 2748779069440) else (if i < 3 then 2473901162496 else (if i < 4 then 0 else 2336462209024))) else (if i < 8 then (if i < 6 then 0 else (if i < 7 then 2267742732288 else 0)) else (if i < 9 then 0 else (if i < 10 then 2233382993920 else 0)))) else (if i < 17 then (if i < 14 then (if i < 12 then 0 else (if i < 13 then 17179869184 else 2199023255552)) else (if i < 15 then 0 else (if i < 16 then 0 else 2207613190144))) else (if i < 20 then (if i < 18 then 0 else (if i < 19 then 0 else 0)) else (if i < 21 then 4294967296 else (if i < 22 then 2199023255552 else 0))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 0 else (if i < 25 then 0 else 2201170739200)) else (if i < 27 then 0 else (if i < 28 then 0 else 0))) else (if i < 32 then (if i < 30 then 0 else (if i < 31 then 2200096997376 else 0)) else (if i < 33 then 0 else (if i < 34 then 0 else 0)))) else (if i < 41 then (if i < 38 then (if i < 36 then 0 else (if i < 37 then 2199560126464 else 0)) else (if i < 39 then 0 else (if i < 40 then 0 else 0))) else (if i < 44 then (if i < 42 then 0 else (if i < 43 then 2199291691008 else 0)) else (if i < 45 then 0 else (if i < 46 then 0 else 0)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then 0 else (if i < 49 then 0 else 2199157473280)) else (if i < 51 then 0 else (if i < 52 then 0 else 0))) else (if i < 56 then (if i < 54 then 0 else (if i < 55 then 0 else 0)) else (if i < 57 then 2199090364416 else (if i < 58 then 0 else 0)))) else (if i < 65 then (if i < 62 then (if i < 60 then 0 else (if i < 61 then 0 else 0)) else (if i < 63 then 0 else (if i < 64 then 0 else 2199056809984))) else (if i < 68 then (if i < 66 then 0 else (if i < 67 then 0 else 0)) else (if i < 69 then 0 else (if i < 70 then 0 else 0))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then 0 else (if i < 73 then 2199040032768 else 0)) else (if i < 75 then 0 else (if i < 76 then 0 else 0))) else (if i < 80 then (if i < 78 then 0 else (if i < 79 then 0 else 0)) else (if i < 81 then 0 else (if i < 82 then 2199031644160 else 0)))) else (if i < 89 then (if i < 86 then (if i < 84 then 0 else (if i < 85 then 0 else 0)) else (if i < 87 then 0 else (if i < 88 then 0 else 0))) else (if i < 92 then (if i < 90 then 0 else (if i < 91 then 2199027449856 else 0)) else (if i < 93 then 0 else (if i < 94 then 0 else 0))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then 0 else 0) else (if i < 98 then 0 else (if i < 99 then 0 else 0))) else (if i < 103 then (if i < 101 then 2199025352704 else (if i < 102 then 0 else 0)) else (if i < 104 then 0 else (if i < 105 then 0 else 0)))) else (if i < 112 then (if i < 109 then (if i < 107 then 0 else (if i < 108 then 0 else 0)) else (if i < 110 then 0 else (if i < 111 then 2199024304128 else 0))) else (if i < 115 then (if i < 113 then 0 else (if i < 114 then 0 else 0)) else (if i < 116 then 0 else (if i < 117 then 0 else 0))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then 0 else (if i < 120 then 0 else 0)) else (if i < 122 then 524288 else (if i < 123 then 0 else 2199023255552))) else (if i < 127 then (if i < 125 then 0 else (if i < 126 then 0 else 0)) else (if i < 128 then 0 else (if i < 129 then 0 else 0)))) else (if i < 136 then (if i < 133 then (if i < 131 then 0 else (if i < 132 then 0 else 2199023517696)) else (if i < 134 then 0 else (if i < 135 then 0 else 0))) else (if i < 139 then (if i < 137 then 0 else (if i < 138 then 0 else 0)) else (if i < 140 then 0 else (if i < 141 then 0 else 0)))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then 0 else (if i < 144 then 0 else 131072)) else (if i < 146 then 2199023255552 else (if i < 147 then 0 else 0))) else (if i < 151 then (if i < 149 then 0 else (if i < 150 then 0 else 0)) else (if i < 152 then 0 else (if i < 153 then 0 else 0)))) else (if i < 160 then (if i < 157 then (if i < 155 then 0 else (if i < 156 then 0 else 2199023321088)) else (if i < 158 then 0 else (if i < 159 then 0 else 0))) else (if i < 163 then (if i < 161 then 0 else (if i < 162 then 0 else 0)) else (if i < 164 then 0 else (if i < 165 then 0 else 0))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then 0 else (if i < 168 then 0 else 32768)) else (if i < 170 then 0 else (if i < 171 then 0 else 0))) else (if i < 175 then (if i < 173 then 0 else (if i < 174 then 0 else 0)) else (if i < 176 then 0 else (if i < 177 then 0 else 0)))) else (if i < 184 then (if i < 181 then (if i < 179 then 0 else (if i < 180 then 2199023271936 else 0)) else (if i < 182 then 0 else (if i < 183 then 0 else 0))) else (if i < 187 then (if i < 185 then 0 else (if i < 186 then 0 else 0)) else (if i < 188 then 0 else (if i < 189 then 0 else 0)))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then 0 else 0) else (if i < 193 then 8192 else (if i < 194 then 0 else 0))) else (if i < 198 then (if i < 196 then 0 else (if i < 197 then 0 else 0)) else (if i < 199 then 0 else (if i < 200 then 0 else 0)))) else (if i < 207 then (if i < 204 then (if i < 202 then 0 else (if i < 203 then 0 else 0)) else (if i < 205 then 0 else (if i < 206 then 4096 else 0))) else (if i < 210 then (if i < 208 then 0 else (if i < 209 then 0 else 0)) else (if i < 211 then 0 else (if i < 212 then 0 else 0))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then 0 else (if i < 215 then 0 else 0)) else (if i < 217 then 0 else (if i < 218 then 2048 else 0))) else (if i < 222 then (if i < 220 then 0 else (if i < 221 then 0 else 0)) else (if i < 223 then 0 else (if i < 224 then 0 else 0)))) else (if i < 231 then (if i < 228 then (if i < 226 then 0 else (if i < 227 then 0 else 0)) else (if i < 229 then 0 else (if i < 230 then 0 else 1024))) else (if i < 234 then (if i < 232 then 0 else (if i < 233 then 0 else 0)) else (if i < 235 then 0 else (if i < 236 then 0 else 0)))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then 0 else (if i < 239 then 0 else 0)) else (if i < 241 then 0 else (if i < 242 then 0 else 0))) else (if i < 246 then (if i < 244 then 0 else (if i < 245 then 512 else 0)) else (if i < 247 then 0 else (if i < 248 then 0 else 0)))) else (if i < 255 then (if i < 252 then (if i < 250 then 0 else (if i < 251 then 0 else 0)) else (if i < 253 then 0 else (if i < 254 then 0 else 0))) else (if i < 258 then (if i < 256 then 0 else (if i < 257 then 0 else 256)) else (if i < 259 then 0 else (if i < 260 then 0 else 0))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then 0 else (if i < 263 then 0 else 0)) else (if i < 265 then 0 else (if i < 266 then 0 else 0))) else (if i < 270 then (if i < 268 then 0 else (if i < 269 then 0 else 0)) else (if i < 271 then 128 else (if i < 272 then 0 else 0)))) else (if i < 279 then (if i < 276 then (if i < 274 then 0 else (if i < 275 then 0 else 0)) else (if i < 277 then 0 else (if i < 278 then 0 else 0))) else (if i < 282 then (if i < 280 then 0 else (if i < 281 then 0 else 0)) else (if i < 283 then 0 else (if i < 284 then 64 else 0))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then 0 else (if i < 287 then 0 else 0)) else (if i < 289 then 0 else (if i < 290 then 0 else 0))) else (if i < 294 then (if i < 292 then 0 else (if i < 293 then 0 else 0)) else (if i < 295 then 0 else (if i < 296 then 0 else 0)))) else (if i < 303 then (if i < 300 then (if i < 298 then 32 else (if i < 299 then 0 else 0)) else (if i < 301 then 0 else (if i < 302 then 0 else 0))) else (if i < 306 then (if i < 304 then 0 else (if i < 305 then 0 else 0)) else (if i < 307 then 0 else (if i < 308 then 0 else 0))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then 0 else (if i < 311 then 0 else 16)) else (if i < 313 then 0 else (if i < 314 then 0 else 0))) else (if i < 318 then (if i < 316 then 0 else (if i < 317 then 0 else 0)) else (if i < 319 then 0 else (if i < 320 then 0 else 0)))) else (if i < 327 then (if i < 324 then (if i < 322 then 0 else (if i < 323 then 0 else 0)) else (if i < 325 then 8 else (if i < 326 then 0 else 0))) else (if i < 330 then (if i < 328 then 0 else (if i < 329 then 0 else 0)) else (if i < 331 then 0 else (if i < 332 then 0 else 0)))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then 0 else (if i < 335 then 0 else 0)) else (if i < 337 then 0 else (if i < 338 then 0 else 0))) else (if i < 342 then (if i < 340 then 4 else (if i < 341 then 0 else 0)) else (if i < 343 then 0 else (if i < 344 then 0 else 0)))) else (if i < 351 then (if i < 348 then (if i < 346 then 0 else (if i < 347 then 0 else 0)) else (if i < 349 then 0 else (if i < 350 then 0 else 0))) else (if i < 354 then (if i < 352 then 0 else (if i < 353 then 2 else 0)) else (if i < 355 then 0 else (if i < 356 then 0 else 0))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then 0 else (if i < 359 then 0 else 0)) else (if i < 361 then 0 else (if i < 362 then 0 else 0))) else (if i < 366 then (if i < 364 then 0 else (if i < 365 then 0 else 0)) else (if i < 367 then 1 else (if i < 368 then 0 else 0)))) else (if i < 375 then (if i < 372 then (if i < 370 then 0 else (if i < 371 then 0 else 0)) else (if i < 373 then 0 else (if i < 374 then 0 else 0))) else (if i < 378 then (if i < 376 then 0 else (if i < 377 then 0 else 0)) else (if i < 379 then 0 else (if i < 380 then 0 else 0))))))))) else 0

/-- Bit mask of the three block tops. -/
def topMask : ℕ := 2462700545224300945410875492859714912206533607838785461319193218551624320181225082860552095438292646369162644422656

def hashKidBit : Kid → ℕ
  | .c _ => 0
  | .h j => 2^j.val

def chainKidBit : Kid → ℕ
  | .c k => 2^k.val
  | .h _ => 0

theorem hashKidBit_test (x : Kid) (j : Fin 381) :
    (hashKidBit x).testBit j = true ↔ x = .h j := by
  cases x <;> simp [hashKidBit, Nat.testBit_two_pow, Fin.ext_iff]

theorem chainKidBit_test (x : Kid) (k : Fin 42) :
    (chainKidBit x).testBit k = true ↔ x = .c k := by
  cases x <;> simp [chainKidBit, Nat.testBit_two_pow, Fin.ext_iff]

theorem khMask_eq_bits (e : Fin 381) : khMask e =
    hashKidBit (kid e 0) ||| hashKidBit (kid e 1) ||| hashKidBit (kid e 2) := by
  revert e
  decide +kernel

theorem kcMask_eq_bits (e : Fin 381) : kcMask e =
    chainKidBit (kid e 0) ||| chainKidBit (kid e 1) ||| chainKidBit (kid e 2) := by
  revert e
  decide +kernel

theorem exists_three (P : Fin 3 → Prop) : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := by
  simp [Fin.exists_fin_succ]

theorem testBit_khMask (e j : Fin 381) :
    (khMask e).testBit j = true ↔ j ∈ kidsH e := by
  rw [khMask_eq_bits, mem_kidsH, exists_three]
  simp [Nat.testBit_or, hashKidBit_test, or_assoc]

theorem testBit_kcMask (e : Fin 381) (k : Fin 42) :
    (kcMask e).testBit k = true ↔ k ∈ kidsC e := by
  rw [kcMask_eq_bits, mem_kidsC, exists_three]
  simp [Nat.testBit_or, chainKidBit_test, or_assoc]


theorem testBit_topMask (j : Fin 381) : topMask.testBit j = true ↔ j ∈ topSet := by
  revert j
  decide +kernel

/-- Chain kids of each node as bit lists, in increasing order. -/
def kcList (i : ℕ) : List (Fin 42) :=
  if i < 381 then (if i < 190 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then [40, 41] else [39, 41]) else (if i < 3 then [38, 41] else (if i < 4 then [] else [37, 41]))) else (if i < 8 then (if i < 6 then [] else (if i < 7 then [36, 41] else [])) else (if i < 9 then [] else (if i < 10 then [35, 41] else [])))) else (if i < 17 then (if i < 14 then (if i < 12 then [] else (if i < 13 then [34] else [41])) else (if i < 15 then [] else (if i < 16 then [] else [33, 41]))) else (if i < 20 then (if i < 18 then [] else (if i < 19 then [] else [])) else (if i < 21 then [32] else (if i < 22 then [41] else []))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then [] else (if i < 25 then [] else [31, 41])) else (if i < 27 then [] else (if i < 28 then [] else []))) else (if i < 32 then (if i < 30 then [] else (if i < 31 then [30, 41] else [])) else (if i < 33 then [] else (if i < 34 then [] else [])))) else (if i < 41 then (if i < 38 then (if i < 36 then [] else (if i < 37 then [29, 41] else [])) else (if i < 39 then [] else (if i < 40 then [] else []))) else (if i < 44 then (if i < 42 then [] else (if i < 43 then [28, 41] else [])) else (if i < 45 then [] else (if i < 46 then [] else [])))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then [] else (if i < 49 then [] else [27, 41])) else (if i < 51 then [] else (if i < 52 then [] else []))) else (if i < 56 then (if i < 54 then [] else (if i < 55 then [] else [])) else (if i < 57 then [26, 41] else (if i < 58 then [] else [])))) else (if i < 65 then (if i < 62 then (if i < 60 then [] else (if i < 61 then [] else [])) else (if i < 63 then [] else (if i < 64 then [] else [25, 41]))) else (if i < 68 then (if i < 66 then [] else (if i < 67 then [] else [])) else (if i < 69 then [] else (if i < 70 then [] else []))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then [] else (if i < 73 then [24, 41] else [])) else (if i < 75 then [] else (if i < 76 then [] else []))) else (if i < 80 then (if i < 78 then [] else (if i < 79 then [] else [])) else (if i < 81 then [] else (if i < 82 then [23, 41] else [])))) else (if i < 89 then (if i < 86 then (if i < 84 then [] else (if i < 85 then [] else [])) else (if i < 87 then [] else (if i < 88 then [] else []))) else (if i < 92 then (if i < 90 then [] else (if i < 91 then [22, 41] else [])) else (if i < 93 then [] else (if i < 94 then [] else []))))))) else (if i < 142 then (if i < 118 then (if i < 106 then (if i < 100 then (if i < 97 then (if i < 96 then [] else []) else (if i < 98 then [] else (if i < 99 then [] else []))) else (if i < 103 then (if i < 101 then [21, 41] else (if i < 102 then [] else [])) else (if i < 104 then [] else (if i < 105 then [] else [])))) else (if i < 112 then (if i < 109 then (if i < 107 then [] else (if i < 108 then [] else [])) else (if i < 110 then [] else (if i < 111 then [20, 41] else []))) else (if i < 115 then (if i < 113 then [] else (if i < 114 then [] else [])) else (if i < 116 then [] else (if i < 117 then [] else []))))) else (if i < 130 then (if i < 124 then (if i < 121 then (if i < 119 then [] else (if i < 120 then [] else [])) else (if i < 122 then [19] else (if i < 123 then [] else [41]))) else (if i < 127 then (if i < 125 then [] else (if i < 126 then [] else [])) else (if i < 128 then [] else (if i < 129 then [] else [])))) else (if i < 136 then (if i < 133 then (if i < 131 then [] else (if i < 132 then [] else [18, 41])) else (if i < 134 then [] else (if i < 135 then [] else []))) else (if i < 139 then (if i < 137 then [] else (if i < 138 then [] else [])) else (if i < 140 then [] else (if i < 141 then [] else [])))))) else (if i < 166 then (if i < 154 then (if i < 148 then (if i < 145 then (if i < 143 then [] else (if i < 144 then [] else [17])) else (if i < 146 then [41] else (if i < 147 then [] else []))) else (if i < 151 then (if i < 149 then [] else (if i < 150 then [] else [])) else (if i < 152 then [] else (if i < 153 then [] else [])))) else (if i < 160 then (if i < 157 then (if i < 155 then [] else (if i < 156 then [] else [16, 41])) else (if i < 158 then [] else (if i < 159 then [] else []))) else (if i < 163 then (if i < 161 then [] else (if i < 162 then [] else [])) else (if i < 164 then [] else (if i < 165 then [] else []))))) else (if i < 178 then (if i < 172 then (if i < 169 then (if i < 167 then [] else (if i < 168 then [] else [15])) else (if i < 170 then [] else (if i < 171 then [] else []))) else (if i < 175 then (if i < 173 then [] else (if i < 174 then [] else [])) else (if i < 176 then [] else (if i < 177 then [] else [])))) else (if i < 184 then (if i < 181 then (if i < 179 then [] else (if i < 180 then [14, 41] else [])) else (if i < 182 then [] else (if i < 183 then [] else []))) else (if i < 187 then (if i < 185 then [] else (if i < 186 then [] else [])) else (if i < 188 then [] else (if i < 189 then [] else [])))))))) else (if i < 285 then (if i < 237 then (if i < 213 then (if i < 201 then (if i < 195 then (if i < 192 then (if i < 191 then [] else []) else (if i < 193 then [13] else (if i < 194 then [] else []))) else (if i < 198 then (if i < 196 then [] else (if i < 197 then [] else [])) else (if i < 199 then [] else (if i < 200 then [] else [])))) else (if i < 207 then (if i < 204 then (if i < 202 then [] else (if i < 203 then [] else [])) else (if i < 205 then [] else (if i < 206 then [12] else []))) else (if i < 210 then (if i < 208 then [] else (if i < 209 then [] else [])) else (if i < 211 then [] else (if i < 212 then [] else []))))) else (if i < 225 then (if i < 219 then (if i < 216 then (if i < 214 then [] else (if i < 215 then [] else [])) else (if i < 217 then [] else (if i < 218 then [11] else []))) else (if i < 222 then (if i < 220 then [] else (if i < 221 then [] else [])) else (if i < 223 then [] else (if i < 224 then [] else [])))) else (if i < 231 then (if i < 228 then (if i < 226 then [] else (if i < 227 then [] else [])) else (if i < 229 then [] else (if i < 230 then [] else [10]))) else (if i < 234 then (if i < 232 then [] else (if i < 233 then [] else [])) else (if i < 235 then [] else (if i < 236 then [] else [])))))) else (if i < 261 then (if i < 249 then (if i < 243 then (if i < 240 then (if i < 238 then [] else (if i < 239 then [] else [])) else (if i < 241 then [] else (if i < 242 then [] else []))) else (if i < 246 then (if i < 244 then [] else (if i < 245 then [9] else [])) else (if i < 247 then [] else (if i < 248 then [] else [])))) else (if i < 255 then (if i < 252 then (if i < 250 then [] else (if i < 251 then [] else [])) else (if i < 253 then [] else (if i < 254 then [] else []))) else (if i < 258 then (if i < 256 then [] else (if i < 257 then [] else [8])) else (if i < 259 then [] else (if i < 260 then [] else []))))) else (if i < 273 then (if i < 267 then (if i < 264 then (if i < 262 then [] else (if i < 263 then [] else [])) else (if i < 265 then [] else (if i < 266 then [] else []))) else (if i < 270 then (if i < 268 then [] else (if i < 269 then [] else [])) else (if i < 271 then [7] else (if i < 272 then [] else [])))) else (if i < 279 then (if i < 276 then (if i < 274 then [] else (if i < 275 then [] else [])) else (if i < 277 then [] else (if i < 278 then [] else []))) else (if i < 282 then (if i < 280 then [] else (if i < 281 then [] else [])) else (if i < 283 then [] else (if i < 284 then [6] else []))))))) else (if i < 333 then (if i < 309 then (if i < 297 then (if i < 291 then (if i < 288 then (if i < 286 then [] else (if i < 287 then [] else [])) else (if i < 289 then [] else (if i < 290 then [] else []))) else (if i < 294 then (if i < 292 then [] else (if i < 293 then [] else [])) else (if i < 295 then [] else (if i < 296 then [] else [])))) else (if i < 303 then (if i < 300 then (if i < 298 then [5] else (if i < 299 then [] else [])) else (if i < 301 then [] else (if i < 302 then [] else []))) else (if i < 306 then (if i < 304 then [] else (if i < 305 then [] else [])) else (if i < 307 then [] else (if i < 308 then [] else []))))) else (if i < 321 then (if i < 315 then (if i < 312 then (if i < 310 then [] else (if i < 311 then [] else [4])) else (if i < 313 then [] else (if i < 314 then [] else []))) else (if i < 318 then (if i < 316 then [] else (if i < 317 then [] else [])) else (if i < 319 then [] else (if i < 320 then [] else [])))) else (if i < 327 then (if i < 324 then (if i < 322 then [] else (if i < 323 then [] else [])) else (if i < 325 then [3] else (if i < 326 then [] else []))) else (if i < 330 then (if i < 328 then [] else (if i < 329 then [] else [])) else (if i < 331 then [] else (if i < 332 then [] else [])))))) else (if i < 357 then (if i < 345 then (if i < 339 then (if i < 336 then (if i < 334 then [] else (if i < 335 then [] else [])) else (if i < 337 then [] else (if i < 338 then [] else []))) else (if i < 342 then (if i < 340 then [2] else (if i < 341 then [] else [])) else (if i < 343 then [] else (if i < 344 then [] else [])))) else (if i < 351 then (if i < 348 then (if i < 346 then [] else (if i < 347 then [] else [])) else (if i < 349 then [] else (if i < 350 then [] else []))) else (if i < 354 then (if i < 352 then [] else (if i < 353 then [1] else [])) else (if i < 355 then [] else (if i < 356 then [] else []))))) else (if i < 369 then (if i < 363 then (if i < 360 then (if i < 358 then [] else (if i < 359 then [] else [])) else (if i < 361 then [] else (if i < 362 then [] else []))) else (if i < 366 then (if i < 364 then [] else (if i < 365 then [] else [])) else (if i < 367 then [0] else (if i < 368 then [] else [])))) else (if i < 375 then (if i < 372 then (if i < 370 then [] else (if i < 371 then [] else [])) else (if i < 373 then [] else (if i < 374 then [] else []))) else (if i < 378 then (if i < 376 then [] else (if i < 377 then [] else [])) else (if i < 379 then [] else (if i < 380 then [] else []))))))))) else []

theorem kcList_eq (j : Fin 381) :
    kcList j = (List.finRange 42).filter fun k : Fin 42 => (kcMask j).testBit k.val := by
  revert j
  decide +kernel

/-- Weight `g` for each chain kid of node `j` not yet marked in `needC`. -/
def newW (g needC j : ℕ) : ℕ :=
  ((kcList j).map fun k : Fin 42 => if needC.testBit k.val then 1 else g).prod

theorem list_prod_map_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).prod = (l.map fun x => if p x then f x else 1).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      by_cases h : p x = true <;> simp [h, ih]

theorem newW_eq (g needC : ℕ) (j : Fin 381) :
    newW g needC j =
      ∏ k : Fin 42, if k ∈ kidsC j ∧ needC.testBit k = false then g else 1 := by
  rw [newW, kcList_eq, list_prod_map_filter, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  have hk := testBit_kcMask j k
  by_cases h1 : k ∈ kidsC j <;> by_cases h2 : needC.testBit k = true <;>
    simp_all

/-- Top-down sum over expanded sets.  An expansion pays `a` and `g` per newly
needed chain; a kept needed node pays `u`. -/
def dfs (a u g : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | n + 1, need, needC =>
      if need.testBit n then
        u * dfs a u g n need needC +
          a * newW g needC n * dfs a u g n (need ||| khMask n) (needC ||| kcMask n)
      else dfs a u g n need needC

attribute [irreducible] dfs

/-- Neededness of a hash node under an initial mask and an expanded set. -/
def NdH (need : ℕ) (E : Finset (Fin 381)) (j : Fin 381) : Prop :=
  need.testBit j = true ∨ ∃ e ∈ E, j ∈ kidsH e

def NdC (needC : ℕ) (E : Finset (Fin 381)) (k : Fin 42) : Prop :=
  needC.testBit k = true ∨ ∃ e ∈ E, k ∈ kidsC e

instance (need : ℕ) (E : Finset (Fin 381)) (j : Fin 381) : Decidable (NdH need E j) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (needC : ℕ) (E : Finset (Fin 381)) (k : Fin 42) : Decidable (NdC needC E k) :=
  inferInstanceAs (Decidable (_ ∨ _))

def low (n : ℕ) : Finset (Fin 381) := Finset.univ.filter fun j => j.val < n

/-- Product weight of an expanded set among the nodes below `n`; zero when an
expanded node is not needed. -/
def wt (a u g need needC n : ℕ) (E : Finset (Fin 381)) : ℕ :=
  (∏ j ∈ low n, if j ∈ E then (if NdH need E j then a else 0)
    else (if NdH need E j then u else 1)) *
  ∏ k : Fin 42, if NdC needC E k ∧ needC.testBit k = false then g else 1

theorem dfs_eq (a u g : ℕ) : ∀ n, n ≤ 381 → ∀ need needC,
    dfs a u g n need needC = ∑ E ∈ (low n).powerset, wt a u g need needC n E
  | 0, _, need, needC => by
      have hlow : low 0 = ∅ := by
        ext j
        simp [low]
      rw [hlow, Finset.powerset_empty, Finset.sum_singleton, dfs, wt, hlow,
        Finset.prod_empty, one_mul]
      symm
      refine Finset.prod_eq_one fun k _ => if_neg ?_
      rintro ⟨h | ⟨e, he, _⟩, h'⟩
      · rw [h] at h'
        exact Bool.noConfusion h'
      · exact absurd he (Finset.notMem_empty e)
  | n + 1, hn, need, needC => by
      have ih := dfs_eq a u g n (by omega)
      let jn : Fin 381 := ⟨n, by omega⟩
      have hlow : low (n + 1) = insert jn (low n) := by
        ext j
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          jn, Fin.ext_iff]
        omega
      have hnot : jn ∉ low n := by simp [low, jn]
      have hbelow : ∀ E ∈ (low n).powerset, ∀ e ∈ E, jn ∉ kidsH e := by
        intro E hE e he hk
        have he' := Finset.mem_powerset.1 hE he
        have h1 := kidsH_lt e jn hk
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        have h2 : n < e.val := h1
        omega
      have hself : jn ∉ kidsH jn := fun hk => lt_irrefl _ (kidsH_lt jn jn hk)
      have hE1 : ∀ E ∈ (low n).powerset, wt a u g need needC (n + 1) E =
          (if need.testBit n then u else 1) * wt a u g need needC n E := by
        intro E hE
        have hjE : jn ∉ E := fun h => hnot (Finset.mem_powerset.1 hE h)
        have hnd : NdH need E jn ↔ need.testBit n = true := by
          constructor
          · rintro (h | ⟨e, he, hk⟩)
            · exact h
            · exact absurd hk (hbelow E hE e he)
          · exact Or.inl
        unfold wt
        rw [hlow, Finset.prod_insert hnot, if_neg hjE]
        simp only [hnd]
        ring
      have hE2 : ∀ E ∈ (low n).powerset, wt a u g need needC (n + 1) (insert jn E) =
          ((if need.testBit n then a else 0) * newW g needC n) *
            wt a u g (need ||| khMask n) (needC ||| kcMask n) n E := by
        intro E hE
        have hnd : NdH need (insert jn E) jn ↔ need.testBit n = true := by
          constructor
          · rintro (h | ⟨e, he, hk⟩)
            · exact h
            · rcases Finset.mem_insert.1 he with rfl | he
              · exact absurd hk hself
              · exact absurd hk (hbelow E hE e he)
          · exact Or.inl
        have hndj : ∀ j : Fin 381,
            NdH need (insert jn E) j ↔ NdH (need ||| khMask n) E j := by
          intro j
          have hk := testBit_khMask jn j
          simp only [NdH, Finset.mem_insert, exists_eq_or_imp, Nat.testBit_or,
            Bool.or_eq_true]
          change _ ↔ (_ ∨ (khMask jn).testBit j = true) ∨ _
          rw [hk]
          tauto
        have hndc : ∀ k : Fin 42,
            (if NdC needC (insert jn E) k ∧ needC.testBit k = false then g else 1) =
              (if k ∈ kidsC jn ∧ needC.testBit k = false then g else 1) *
              (if NdC (needC ||| kcMask n) E k ∧
                (needC ||| kcMask n).testBit k = false then g else 1) := by
          intro k
          have hk : (kcMask n).testBit k = true ↔ k ∈ kidsC jn := testBit_kcMask jn k
          simp only [NdC, Finset.mem_insert, exists_eq_or_imp, Nat.testBit_or]
          by_cases h1 : needC.testBit k = true <;> by_cases h2 : k ∈ kidsC jn <;>
            by_cases h3 : ∃ e ∈ E, k ∈ kidsC e <;> simp_all
        have hrest : ∀ j ∈ low n,
            (if j ∈ insert jn E then (if NdH need (insert jn E) j then a else 0)
              else (if NdH need (insert jn E) j then u else 1)) =
            (if j ∈ E then (if NdH (need ||| khMask n) E j then a else 0)
              else (if NdH (need ||| khMask n) E j then u else 1)) := by
          intro j hj
          have hne : j ≠ jn := fun h => hnot (h ▸ hj)
          simp only [Finset.mem_insert, hne, false_or, hndj]
        unfold wt
        rw [hlow, Finset.prod_insert hnot, if_pos (Finset.mem_insert_self _ _),
          Finset.prod_congr rfl hrest]
        have hnw : newW g needC n =
            ∏ k : Fin 42, if k ∈ kidsC jn ∧ needC.testBit k = false then g else 1 :=
          newW_eq g needC jn
        rw [Finset.prod_congr rfl fun k _ => hndc k, Finset.prod_mul_distrib, ← hnw]
        simp only [hnd]
        ring
      rw [hlow, Finset.sum_powerset_insert hnot, Finset.sum_congr rfl hE1,
        Finset.sum_congr rfl hE2, ← Finset.mul_sum, ← Finset.mul_sum, ← ih need needC,
        ← ih (need ||| khMask n) (needC ||| kcMask n), dfs]
      by_cases h : need.testBit n = true <;> simp [h]

theorem low_381 : low 381 = Finset.univ := by
  ext j
  simp [low]

theorem wt_top (a u g : ℕ) (E : Finset (Fin 381)) :
    wt a u g topMask 0 381 E = if ShapeValid E then
      a ^ E.card * u ^ (neededH E \ E).card * g ^ (neededC E).card else 0 := by
  have hH : ∀ j, NdH topMask E j ↔ j ∈ neededH E := by
    intro j
    simp only [NdH, testBit_topMask, neededH, Finset.mem_union, Finset.mem_biUnion]
  have hC : ∀ k : Fin 42, (NdC 0 E k ∧ Nat.testBit 0 k = false) ↔ k ∈ neededC E := by
    intro k
    simp [NdC, neededC]
  unfold wt
  simp only [hH, hC, low_381]
  rw [Finset.prod_ite, Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const, Finset.prod_const]
  have hsd : (Finset.univ.filter fun j => j ∉ E) ∩ neededH E = neededH E \ E := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    tauto
  have hE : (Finset.univ.filter fun j => j ∈ E) = E := by
    ext j
    simp
  rw [hsd, hE]
  split_ifs with hv
  · rw [Finset.prod_congr rfl fun j hj => if_pos (hv hj), Finset.prod_const]
  · obtain ⟨j, hj, hjn⟩ := Finset.not_subset.1 hv
    rw [Finset.prod_eq_zero hj (if_neg hjn), zero_mul, zero_mul]

theorem sum_validShapes_eq_dfs (a u g : ℕ) :
    ∑ E ∈ validShapes, a ^ E.card * u ^ (neededH E \ E).card * g ^ (neededC E).card =
      dfs a u g 381 topMask 0 := by
  rw [dfs_eq a u g 381 le_rfl, low_381, Finset.powerset_univ, validShapes, Finset.sum_filter]
  exact Finset.sum_congr rfl fun E _ => (wt_top a u g E).symm

/-! ## Merged-state evaluation of `dfs`

`dfs` depends only on the bits of `need` below the current level and on the
chain bits that nodes below the level can still read (`chainMask n`).  A
forward pass keeps a list of weighted states, prunes those bits, and merges
equal states; the recursion collapses to at most 255 states per
level. -/

/-- Chain bits read by the nodes below level `n`. -/
def chainMask (i : ℕ) : ℕ :=
  if i < 382 then (if i < 191 then (if i < 95 then (if i < 47 then (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 0 else 3298534883328) else (if i < 3 then 3848290697216 else (if i < 4 then 4123168604160 else 4123168604160))) else (if i < 8 then (if i < 6 then 4260607557632 else (if i < 7 then 4260607557632 else 4329327034368)) else (if i < 9 then 4329327034368 else (if i < 10 then 4329327034368 else 4363686772736)))) else (if i < 17 then (if i < 14 then (if i < 12 then 4363686772736 else (if i < 13 then 4363686772736 else 4380866641920)) else (if i < 15 then 4380866641920 else (if i < 16 then 4380866641920 else 4380866641920))) else (if i < 20 then (if i < 18 then 4389456576512 else (if i < 19 then 4389456576512 else 4389456576512)) else (if i < 21 then 4389456576512 else (if i < 22 then 4393751543808 else 4393751543808))))) else (if i < 35 then (if i < 29 then (if i < 26 then (if i < 24 then 4393751543808 else (if i < 25 then 4393751543808 else 4393751543808)) else (if i < 27 then 4395899027456 else (if i < 28 then 4395899027456 else 4395899027456))) else (if i < 32 then (if i < 30 then 4395899027456 else (if i < 31 then 4395899027456 else 4396972769280)) else (if i < 33 then 4396972769280 else (if i < 34 then 4396972769280 else 4396972769280)))) else (if i < 41 then (if i < 38 then (if i < 36 then 4396972769280 else (if i < 37 then 4396972769280 else 4397509640192)) else (if i < 39 then 4397509640192 else (if i < 40 then 4397509640192 else 4397509640192))) else (if i < 44 then (if i < 42 then 4397509640192 else (if i < 43 then 4397509640192 else 4397778075648)) else (if i < 45 then 4397778075648 else (if i < 46 then 4397778075648 else 4397778075648)))))) else (if i < 71 then (if i < 59 then (if i < 53 then (if i < 50 then (if i < 48 then 4397778075648 else (if i < 49 then 4397778075648 else 4397778075648)) else (if i < 51 then 4397912293376 else (if i < 52 then 4397912293376 else 4397912293376))) else (if i < 56 then (if i < 54 then 4397912293376 else (if i < 55 then 4397912293376 else 4397912293376)) else (if i < 57 then 4397912293376 else (if i < 58 then 4397979402240 else 4397979402240)))) else (if i < 65 then (if i < 62 then (if i < 60 then 4397979402240 else (if i < 61 then 4397979402240 else 4397979402240)) else (if i < 63 then 4397979402240 else (if i < 64 then 4397979402240 else 4397979402240))) else (if i < 68 then (if i < 66 then 4398012956672 else (if i < 67 then 4398012956672 else 4398012956672)) else (if i < 69 then 4398012956672 else (if i < 70 then 4398012956672 else 4398012956672))))) else (if i < 83 then (if i < 77 then (if i < 74 then (if i < 72 then 4398012956672 else (if i < 73 then 4398012956672 else 4398029733888)) else (if i < 75 then 4398029733888 else (if i < 76 then 4398029733888 else 4398029733888))) else (if i < 80 then (if i < 78 then 4398029733888 else (if i < 79 then 4398029733888 else 4398029733888)) else (if i < 81 then 4398029733888 else (if i < 82 then 4398029733888 else 4398038122496)))) else (if i < 89 then (if i < 86 then (if i < 84 then 4398038122496 else (if i < 85 then 4398038122496 else 4398038122496)) else (if i < 87 then 4398038122496 else (if i < 88 then 4398038122496 else 4398038122496))) else (if i < 92 then (if i < 90 then 4398038122496 else (if i < 91 then 4398038122496 else 4398042316800)) else (if i < 93 then 4398042316800 else (if i < 94 then 4398042316800 else 4398042316800))))))) else (if i < 143 then (if i < 119 then (if i < 107 then (if i < 101 then (if i < 98 then (if i < 96 then 4398042316800 else (if i < 97 then 4398042316800 else 4398042316800)) else (if i < 99 then 4398042316800 else (if i < 100 then 4398042316800 else 4398042316800))) else (if i < 104 then (if i < 102 then 4398044413952 else (if i < 103 then 4398044413952 else 4398044413952)) else (if i < 105 then 4398044413952 else (if i < 106 then 4398044413952 else 4398044413952)))) else (if i < 113 then (if i < 110 then (if i < 108 then 4398044413952 else (if i < 109 then 4398044413952 else 4398044413952)) else (if i < 111 then 4398044413952 else (if i < 112 then 4398045462528 else 4398045462528))) else (if i < 116 then (if i < 114 then 4398045462528 else (if i < 115 then 4398045462528 else 4398045462528)) else (if i < 117 then 4398045462528 else (if i < 118 then 4398045462528 else 4398045462528))))) else (if i < 131 then (if i < 125 then (if i < 122 then (if i < 120 then 4398045462528 else (if i < 121 then 4398045462528 else 4398045462528)) else (if i < 123 then 4398045986816 else (if i < 124 then 4398045986816 else 4398045986816))) else (if i < 128 then (if i < 126 then 4398045986816 else (if i < 127 then 4398045986816 else 4398045986816)) else (if i < 129 then 4398045986816 else (if i < 130 then 4398045986816 else 4398045986816)))) else (if i < 137 then (if i < 134 then (if i < 132 then 4398045986816 else (if i < 133 then 4398045986816 else 4398046248960)) else (if i < 135 then 4398046248960 else (if i < 136 then 4398046248960 else 4398046248960))) else (if i < 140 then (if i < 138 then 4398046248960 else (if i < 139 then 4398046248960 else 4398046248960)) else (if i < 141 then 4398046248960 else (if i < 142 then 4398046248960 else 4398046248960)))))) else (if i < 167 then (if i < 155 then (if i < 149 then (if i < 146 then (if i < 144 then 4398046248960 else (if i < 145 then 4398046248960 else 4398046380032)) else (if i < 147 then 4398046380032 else (if i < 148 then 4398046380032 else 4398046380032))) else (if i < 152 then (if i < 150 then 4398046380032 else (if i < 151 then 4398046380032 else 4398046380032)) else (if i < 153 then 4398046380032 else (if i < 154 then 4398046380032 else 4398046380032)))) else (if i < 161 then (if i < 158 then (if i < 156 then 4398046380032 else (if i < 157 then 4398046380032 else 4398046445568)) else (if i < 159 then 4398046445568 else (if i < 160 then 4398046445568 else 4398046445568))) else (if i < 164 then (if i < 162 then 4398046445568 else (if i < 163 then 4398046445568 else 4398046445568)) else (if i < 165 then 4398046445568 else (if i < 166 then 4398046445568 else 4398046445568))))) else (if i < 179 then (if i < 173 then (if i < 170 then (if i < 168 then 4398046445568 else (if i < 169 then 4398046445568 else 4398046478336)) else (if i < 171 then 4398046478336 else (if i < 172 then 4398046478336 else 4398046478336))) else (if i < 176 then (if i < 174 then 4398046478336 else (if i < 175 then 4398046478336 else 4398046478336)) else (if i < 177 then 4398046478336 else (if i < 178 then 4398046478336 else 4398046478336)))) else (if i < 185 then (if i < 182 then (if i < 180 then 4398046478336 else (if i < 181 then 4398046494720 else 4398046494720)) else (if i < 183 then 4398046494720 else (if i < 184 then 4398046494720 else 4398046494720))) else (if i < 188 then (if i < 186 then 4398046494720 else (if i < 187 then 4398046494720 else 4398046494720)) else (if i < 189 then 4398046494720 else (if i < 190 then 4398046494720 else 4398046494720)))))))) else (if i < 286 then (if i < 238 then (if i < 214 then (if i < 202 then (if i < 196 then (if i < 193 then (if i < 192 then 4398046494720 else 4398046494720) else (if i < 194 then 4398046502912 else (if i < 195 then 4398046502912 else 4398046502912))) else (if i < 199 then (if i < 197 then 4398046502912 else (if i < 198 then 4398046502912 else 4398046502912)) else (if i < 200 then 4398046502912 else (if i < 201 then 4398046502912 else 4398046502912)))) else (if i < 208 then (if i < 205 then (if i < 203 then 4398046502912 else (if i < 204 then 4398046502912 else 4398046502912)) else (if i < 206 then 4398046502912 else (if i < 207 then 4398046507008 else 4398046507008))) else (if i < 211 then (if i < 209 then 4398046507008 else (if i < 210 then 4398046507008 else 4398046507008)) else (if i < 212 then 4398046507008 else (if i < 213 then 4398046507008 else 4398046507008))))) else (if i < 226 then (if i < 220 then (if i < 217 then (if i < 215 then 4398046507008 else (if i < 216 then 4398046507008 else 4398046507008)) else (if i < 218 then 4398046507008 else (if i < 219 then 4398046509056 else 4398046509056))) else (if i < 223 then (if i < 221 then 4398046509056 else (if i < 222 then 4398046509056 else 4398046509056)) else (if i < 224 then 4398046509056 else (if i < 225 then 4398046509056 else 4398046509056)))) else (if i < 232 then (if i < 229 then (if i < 227 then 4398046509056 else (if i < 228 then 4398046509056 else 4398046509056)) else (if i < 230 then 4398046509056 else (if i < 231 then 4398046509056 else 4398046510080))) else (if i < 235 then (if i < 233 then 4398046510080 else (if i < 234 then 4398046510080 else 4398046510080)) else (if i < 236 then 4398046510080 else (if i < 237 then 4398046510080 else 4398046510080)))))) else (if i < 262 then (if i < 250 then (if i < 244 then (if i < 241 then (if i < 239 then 4398046510080 else (if i < 240 then 4398046510080 else 4398046510080)) else (if i < 242 then 4398046510080 else (if i < 243 then 4398046510080 else 4398046510080))) else (if i < 247 then (if i < 245 then 4398046510080 else (if i < 246 then 4398046510592 else 4398046510592)) else (if i < 248 then 4398046510592 else (if i < 249 then 4398046510592 else 4398046510592)))) else (if i < 256 then (if i < 253 then (if i < 251 then 4398046510592 else (if i < 252 then 4398046510592 else 4398046510592)) else (if i < 254 then 4398046510592 else (if i < 255 then 4398046510592 else 4398046510592))) else (if i < 259 then (if i < 257 then 4398046510592 else (if i < 258 then 4398046510592 else 4398046510848)) else (if i < 260 then 4398046510848 else (if i < 261 then 4398046510848 else 4398046510848))))) else (if i < 274 then (if i < 268 then (if i < 265 then (if i < 263 then 4398046510848 else (if i < 264 then 4398046510848 else 4398046510848)) else (if i < 266 then 4398046510848 else (if i < 267 then 4398046510848 else 4398046510848))) else (if i < 271 then (if i < 269 then 4398046510848 else (if i < 270 then 4398046510848 else 4398046510848)) else (if i < 272 then 4398046510976 else (if i < 273 then 4398046510976 else 4398046510976)))) else (if i < 280 then (if i < 277 then (if i < 275 then 4398046510976 else (if i < 276 then 4398046510976 else 4398046510976)) else (if i < 278 then 4398046510976 else (if i < 279 then 4398046510976 else 4398046510976))) else (if i < 283 then (if i < 281 then 4398046510976 else (if i < 282 then 4398046510976 else 4398046510976)) else (if i < 284 then 4398046510976 else (if i < 285 then 4398046511040 else 4398046511040))))))) else (if i < 334 then (if i < 310 then (if i < 298 then (if i < 292 then (if i < 289 then (if i < 287 then 4398046511040 else (if i < 288 then 4398046511040 else 4398046511040)) else (if i < 290 then 4398046511040 else (if i < 291 then 4398046511040 else 4398046511040))) else (if i < 295 then (if i < 293 then 4398046511040 else (if i < 294 then 4398046511040 else 4398046511040)) else (if i < 296 then 4398046511040 else (if i < 297 then 4398046511040 else 4398046511040)))) else (if i < 304 then (if i < 301 then (if i < 299 then 4398046511072 else (if i < 300 then 4398046511072 else 4398046511072)) else (if i < 302 then 4398046511072 else (if i < 303 then 4398046511072 else 4398046511072))) else (if i < 307 then (if i < 305 then 4398046511072 else (if i < 306 then 4398046511072 else 4398046511072)) else (if i < 308 then 4398046511072 else (if i < 309 then 4398046511072 else 4398046511072))))) else (if i < 322 then (if i < 316 then (if i < 313 then (if i < 311 then 4398046511072 else (if i < 312 then 4398046511072 else 4398046511088)) else (if i < 314 then 4398046511088 else (if i < 315 then 4398046511088 else 4398046511088))) else (if i < 319 then (if i < 317 then 4398046511088 else (if i < 318 then 4398046511088 else 4398046511088)) else (if i < 320 then 4398046511088 else (if i < 321 then 4398046511088 else 4398046511088)))) else (if i < 328 then (if i < 325 then (if i < 323 then 4398046511088 else (if i < 324 then 4398046511088 else 4398046511088)) else (if i < 326 then 4398046511096 else (if i < 327 then 4398046511096 else 4398046511096))) else (if i < 331 then (if i < 329 then 4398046511096 else (if i < 330 then 4398046511096 else 4398046511096)) else (if i < 332 then 4398046511096 else (if i < 333 then 4398046511096 else 4398046511096)))))) else (if i < 358 then (if i < 346 then (if i < 340 then (if i < 337 then (if i < 335 then 4398046511096 else (if i < 336 then 4398046511096 else 4398046511096)) else (if i < 338 then 4398046511096 else (if i < 339 then 4398046511096 else 4398046511096))) else (if i < 343 then (if i < 341 then 4398046511100 else (if i < 342 then 4398046511100 else 4398046511100)) else (if i < 344 then 4398046511100 else (if i < 345 then 4398046511100 else 4398046511100)))) else (if i < 352 then (if i < 349 then (if i < 347 then 4398046511100 else (if i < 348 then 4398046511100 else 4398046511100)) else (if i < 350 then 4398046511100 else (if i < 351 then 4398046511100 else 4398046511100))) else (if i < 355 then (if i < 353 then 4398046511100 else (if i < 354 then 4398046511102 else 4398046511102)) else (if i < 356 then 4398046511102 else (if i < 357 then 4398046511102 else 4398046511102))))) else (if i < 370 then (if i < 364 then (if i < 361 then (if i < 359 then 4398046511102 else (if i < 360 then 4398046511102 else 4398046511102)) else (if i < 362 then 4398046511102 else (if i < 363 then 4398046511102 else 4398046511102))) else (if i < 367 then (if i < 365 then 4398046511102 else (if i < 366 then 4398046511102 else 4398046511102)) else (if i < 368 then 4398046511103 else (if i < 369 then 4398046511103 else 4398046511103)))) else (if i < 376 then (if i < 373 then (if i < 371 then 4398046511103 else (if i < 372 then 4398046511103 else 4398046511103)) else (if i < 374 then 4398046511103 else (if i < 375 then 4398046511103 else 4398046511103))) else (if i < 379 then (if i < 377 then 4398046511103 else (if i < 378 then 4398046511103 else 4398046511103)) else (if i < 380 then 4398046511103 else (if i < 381 then 4398046511103 else 4398046511103))))))))) else 4398046511103

theorem chainMask_succ (j : Fin 381) :
    chainMask (j.val + 1) = chainMask j.val ||| kcMask j.val := by
  revert j
  decide +kernel

theorem newW_congr (g y y' n : ℕ) (hn : n < 381)
    (h : ∀ k, (kcMask n).testBit k = true → y.testBit k = y'.testBit k) :
    newW g y n = newW g y' n := by
  have e1 : newW g y n = _ := newW_eq g y ⟨n, hn⟩
  have e2 : newW g y' n = _ := newW_eq g y' ⟨n, hn⟩
  rw [e1, e2]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ kidsC ⟨n, hn⟩
  · rw [h k ((testBit_kcMask ⟨n, hn⟩ k).2 hk)]
  · simp [hk]

theorem dfs_congr (a u g : ℕ) : ∀ n, n ≤ 381 → ∀ x x' y y' : ℕ,
    (∀ k < n, x.testBit k = x'.testBit k) →
    (∀ k, (chainMask n).testBit k = true → y.testBit k = y'.testBit k) →
    dfs a u g n x y = dfs a u g n x' y'
  | 0, _, _, _, _, _, _, _ => by rw [dfs, dfs]
  | n + 1, hn, x, x', y, y', hx, hy => by
      have hcm : ∀ k, (chainMask (n + 1)).testBit k =
          ((chainMask n).testBit k || (kcMask n).testBit k) := fun k => by
        rw [chainMask_succ ⟨n, by omega⟩, Nat.testBit_or]
      have hx' : ∀ k < n, x.testBit k = x'.testBit k := fun k hk => hx k (by omega)
      have hy' : ∀ k, (chainMask n).testBit k = true → y.testBit k = y'.testBit k :=
        fun k hk => hy k (by rw [hcm, hk, Bool.true_or])
      have h1 := dfs_congr a u g n (by omega) x x' y y' hx' hy'
      have h2 := dfs_congr a u g n (by omega) (x ||| khMask n) (x' ||| khMask n)
        (y ||| kcMask n) (y' ||| kcMask n)
        (fun k hk => by rw [Nat.testBit_or, Nat.testBit_or, hx' k hk])
        (fun k hk => by rw [Nat.testBit_or, Nat.testBit_or, hy' k hk])
      have h3 := newW_congr g y y' n (by omega)
        (fun k hk => hy k (by rw [hcm, hk, Bool.or_true]))
      rw [dfs, dfs, hx n (by omega), h1, h2, h3]

abbrev DfsState := ℕ × ℕ × ℕ

/-- Weighted value of a state list `(need, needC, weight)` at level `n`. -/
def stVal (a u g n : ℕ) (L : List DfsState) : ℕ :=
  (L.map fun s => s.2.2 * dfs a u g n s.1 s.2.1).sum

theorem stVal_cons (a u g n : ℕ) (s : DfsState) (L : List DfsState) :
    stVal a u g n (s :: L) = s.2.2 * dfs a u g n s.1 s.2.1 + stVal a u g n L := by
  simp [stVal]

def stStops (u n : ℕ) : List DfsState → List DfsState
  | [] => []
  | (x, y, w) :: L =>
      (x, y, if x.testBit n then w * u else w) :: stStops u n L

def stExpands (a g n : ℕ) : List DfsState → List DfsState
  | [] => []
  | (x, y, w) :: L =>
      if x.testBit n then
        (x ||| khMask n, y ||| kcMask n, w * (a * newW g y n)) :: stExpands a g n L
      else stExpands a g n L

def stStep (a u g n : ℕ) (L : List DfsState) : List DfsState :=
  stStops u n L ++ stExpands a g n L

theorem stVal_append (a u g n : ℕ) (L K : List DfsState) :
    stVal a u g n (L ++ K) = stVal a u g n L + stVal a u g n K := by
  simp [stVal, List.map_append, List.sum_append]

theorem stVal_split (a u g n : ℕ) (L : List DfsState) :
    stVal a u g (n + 1) L =
      stVal a u g n (stStops u n L) + stVal a u g n (stExpands a g n L) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      obtain ⟨x, y, w⟩ := s
      rw [stVal_cons, ih, dfs, stStops, stExpands, stVal_cons]
      by_cases h : x.testBit n = true
      · simp only [h, ↓reduceIte, stVal_cons]
        ring
      · simp only [h, ↓reduceIte, stVal_cons, Bool.false_eq_true]
        omega

theorem stVal_step (a u g n : ℕ) (L : List DfsState) :
    stVal a u g (n + 1) L = stVal a u g n (stStep a u g n L) := by
  rw [stStep, stVal_append, stVal_split]


def stIns (e : DfsState) : List DfsState → List DfsState
  | [] => [e]
  | f :: L => if e.1 = f.1 ∧ e.2.1 = f.2.1 then (f.1, f.2.1, e.2.2 + f.2.2) :: L
      else f :: stIns e L

theorem stVal_ins (a u g n : ℕ) (e : DfsState) (L : List DfsState) :
    stVal a u g n (stIns e L) = e.2.2 * dfs a u g n e.1 e.2.1 + stVal a u g n L := by
  induction L with
  | nil => simp [stIns, stVal]
  | cons f L ih =>
      rw [stIns]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [stVal_cons, stVal_cons, h1, h2]
        dsimp only
        ring
      · rw [stVal_cons, stVal_cons, ih]
        ring

def stCombine (e : DfsState) : List DfsState → List DfsState
  | [] => [e]
  | f :: L =>
      if e.1 = f.1 ∧ e.2.1 = f.2.1 then
        stCombine (f.1, f.2.1, e.2.2 + f.2.2) L
      else e :: stCombine f L

theorem stVal_combine (a u g n : ℕ) (e : DfsState) (L : List DfsState) :
    stVal a u g n (stCombine e L) =
      e.2.2 * dfs a u g n e.1 e.2.1 + stVal a u g n L := by
  induction L generalizing e with
  | nil => simp [stCombine, stVal]
  | cons f L ih =>
      rw [stCombine]
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [ih, stVal_cons, h1, h2]
        dsimp only
        ring
      · rw [stVal_cons, stVal_cons, ih]

def stOrder (e f : DfsState) : Bool :=
  e.1 < f.1 || (e.1 == f.1 && e.2.1 ≤ f.2.1)

def stJoin : ℕ → List DfsState → List DfsState → List DfsState
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
      if x.1 = y.1 ∧ x.2.1 = y.2.1 then
        (x.1, x.2.1, x.2.2 + y.2.2) :: stJoin fuel xs ys
      else if stOrder x y then x :: stJoin fuel xs (y :: ys)
      else y :: stJoin fuel (x :: xs) ys

theorem stVal_join (a u g n fuel : ℕ) (xs ys : List DfsState) :
    stVal a u g n (stJoin fuel xs ys) = stVal a u g n xs + stVal a u g n ys := by
  induction fuel generalizing xs ys with
  | zero => simp [stJoin, stVal]
  | succ fuel ih =>
      cases xs with
      | nil => simp [stJoin, stVal]
      | cons x xs =>
          cases ys with
          | nil => simp [stJoin, stVal]
          | cons y ys =>
              rw [stJoin]
              split_ifs with h ho
              · obtain ⟨h1, h2⟩ := h
                simp only [stVal_cons, ih, h1, h2]
                ring
              · simp only [stVal_cons, ih]
                omega
              · simp only [stVal_cons, ih]
                omega

def stPairRuns : List (List DfsState) → List (List DfsState)
  | x :: y :: rest => stJoin (x.length + y.length) x y :: stPairRuns rest
  | runs => runs

def stTotal (a u g n : ℕ) (runs : List (List DfsState)) : ℕ :=
  (runs.map (stVal a u g n)).sum

theorem stTotal_pair (a u g n : ℕ) : ∀ runs,
    stTotal a u g n (stPairRuns runs) = stTotal a u g n runs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      simp only [stPairRuns, stTotal, List.map_cons, List.sum_cons]
      rw [stVal_join, ← stTotal, stTotal_pair, stTotal]
      omega

theorem stVal_flatten (a u g n : ℕ) (runs : List (List DfsState)) :
    stVal a u g n runs.flatten = stTotal a u g n runs := by
  induction runs with
  | nil => rfl
  | cons run rest ih =>
      simpa [stVal, stTotal, List.sum_append] using ih

def stSortRuns : ℕ → List (List DfsState) → List DfsState
  | 0, runs => runs.flatten
  | _ + 1, [] => []
  | _ + 1, [run] => run
  | fuel + 1, runs => stSortRuns fuel (stPairRuns runs)

theorem stVal_sortRuns (a u g n fuel : ℕ) (runs : List (List DfsState)) :
    stVal a u g n (stSortRuns fuel runs) = stTotal a u g n runs := by
  induction fuel generalizing runs with
  | zero => exact stVal_flatten a u g n runs
  | succ fuel ih =>
      cases runs with
      | nil => rfl
      | cons run rest =>
          cases rest with
          | nil => simp [stSortRuns, stTotal]
          | cons run' rest => rw [stSortRuns, ih, stTotal_pair] <;> simp

def stRunsAux (prev : DfsState) (acc : List DfsState) :
    List DfsState → List (List DfsState)
  | [] => [(prev :: acc).reverse]
  | e :: L => if stOrder prev e then stRunsAux e (prev :: acc) L
      else (prev :: acc).reverse :: stRunsAux e [] L

theorem stVal_reverse (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n L.reverse = stVal a u g n L := by
  simp [stVal, List.map_reverse, List.sum_reverse]

theorem stTotal_runsAux (a u g n : ℕ) (prev : DfsState) (acc L : List DfsState) :
    stTotal a u g n (stRunsAux prev acc L) =
      stVal a u g n (prev :: acc) + stVal a u g n L := by
  induction L generalizing prev acc with
  | nil => simp [stRunsAux, stTotal, stVal, Nat.add_comm]
  | cons e L ih =>
      rw [stRunsAux]
      split
      · rw [ih]
        simp only [stVal_cons]
        omega
      · change stVal a u g n ((prev :: acc).reverse) +
          stTotal a u g n (stRunsAux e [] L) = _
        rw [stVal_reverse, ih]
        simp only [stVal_cons]
        have hz : stVal a u g n [] = 0 := rfl
        rw [hz]
        omega

def stRuns : List DfsState → List (List DfsState)
  | [] => []
  | e :: L => stRunsAux e [] L

theorem stTotal_runs (a u g n : ℕ) (L : List DfsState) :
    stTotal a u g n (stRuns L) = stVal a u g n L := by
  cases L with
  | nil => rfl
  | cons e L =>
      rw [stRuns, stTotal_runsAux, stVal_cons, stVal_cons]
      simp [stVal]

def stSort (L : List DfsState) : List DfsState :=
  stSortRuns L.length (stRuns L)

theorem stVal_sort (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n (stSort L) = stVal a u g n L := by
  rw [stSort, stVal_sortRuns]
  exact stTotal_runs a u g n L

def stMerge (L : List DfsState) : List DfsState :=
  match stSort L with
  | [] => []
  | e :: rest => stCombine e rest

theorem stVal_merge (a u g n : ℕ) (L : List DfsState) :
    stVal a u g n (stMerge L) = stVal a u g n L := by
  rw [← stVal_sort a u g n L]
  cases h : stSort L with
  | nil => simp only [stMerge, h]
  | cons e rest => simp only [stMerge, h, stVal_combine, stVal_cons]

example : stMerge [(4, 2, 7), (1, 3, 4), (4, 2, 9)] =
    [(1, 3, 4), (4, 2, 16)] := by decide +kernel


def stPrune (n : ℕ) (L : List DfsState) : List DfsState :=
  L.map fun s => (s.1 % 2 ^ n, s.2.1 &&& chainMask n, s.2.2)

theorem stVal_prune (a u g n : ℕ) (hn : n ≤ 381) (L : List DfsState) :
    stVal a u g n (stPrune n L) = stVal a u g n L := by
  simp only [stVal, stPrune, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  rw [dfs_congr a u g n hn (s.1 % 2 ^ n) s.1 (s.2.1 &&& chainMask n) s.2.1
    (fun k hk => by simp [Nat.testBit_mod_two_pow, hk])
    (fun k hk => by simp [Nat.testBit_and, hk])]

def stRun (a u g : ℕ) : ℕ → List DfsState → List DfsState
  | 0, L => L
  | n + 1, L => stRun a u g n (stMerge (stPrune n (stStep a u g n L)))

attribute [irreducible] stRun

theorem stVal_run (a u g : ℕ) : ∀ n, n ≤ 381 → ∀ L : List DfsState,
    stVal a u g n L = stVal a u g 0 (stRun a u g n L)
  | 0, _, _ => by rw [stRun]
  | n + 1, hn, L => by
      rw [stVal_step, stRun, ← stVal_run a u g n (by omega), stVal_merge,
        stVal_prune a u g n (by omega)]

theorem stVal_zero (a u g : ℕ) (L : List DfsState) :
    stVal a u g 0 L = (L.map fun s => s.2.2).sum := by
  induction L with
  | nil => rfl
  | cons s L ih => rw [stVal_cons, ih, dfs, mul_one, List.map_cons, List.sum_cons]

theorem dfs_top_eq_run (a u g : ℕ) :
    dfs a u g 381 topMask 0 = ((stRun a u g 381 [(topMask, 0, 1)]).map fun s => s.2.2).sum := by
  rw [← stVal_zero, ← stVal_run a u g 381 le_rfl, stVal_cons]
  simp [stVal]

def stClip (m : ℕ) : List DfsState → List DfsState
  | [] => []
  | s :: L => if s.2.2 % m = 0 then stClip m L
      else (s.1, s.2.1, s.2.2 % m) :: stClip m L

theorem stVal_clip (a u g n m : ℕ) (L : List DfsState) :
    stVal a u g n (stClip m L) % m = stVal a u g n L % m := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      rw [stClip]
      split_ifs with h
      · rw [ih, stVal_cons]
        simp only [Nat.add_mod, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.mod_mod]
      · rw [stVal_cons, stVal_cons]
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ih]

def stRunMod (m a u g : ℕ) : ℕ → List DfsState → List DfsState
  | 0, L => L
  | n + 1, L => stRunMod m a u g n (stMerge (stClip m (stPrune n (stStep a u g n L))))

attribute [irreducible] stRunMod

theorem stVal_runMod (m a u g : ℕ) : ∀ n, n ≤ 381 → ∀ L : List DfsState,
    stVal a u g n L % m = stVal a u g 0 (stRunMod m a u g n L) % m
  | 0, _, _ => by rw [stRunMod]
  | n + 1, hn, L => by
      rw [stVal_step, stRunMod, ← stVal_runMod m a u g n (by omega), stVal_merge,
        stVal_clip, stVal_prune a u g n (by omega)]

theorem dfs_top_mod (m a u g : ℕ) :
    dfs a u g 381 topMask 0 % m =
      ((stRunMod m a u g 381 [(topMask, 0, 1)]).map fun s => s.2.2).sum % m := by
  rw [← stVal_zero, ← stVal_runMod m a u g 381 le_rfl, stVal_cons]
  simp [stVal]

theorem dfs_top_digit_mod (a u g b d : ℕ) :
    dfs a u g 381 topMask 0 / b ^ d % b =
      (((stRunMod (b^(d+1)) a u g 381 [(topMask, 0, 1)]).map fun s => s.2.2).sum %
        b^(d+1)) / b^d := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, dfs_top_mod]


theorem dfs_drop (a u g n k x y : ℕ) (hk : k ≤ n) (hx : x < 2^k) :
    dfs a u g n x y = dfs a u g k x y := by
  induction n with
  | zero =>
      have : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      by_cases hkn : k ≤ n
      · have hbit : x.testBit n = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hkn))
        rw [dfs, hbit]
        exact ih hkn
      · have : k = n + 1 := by omega
        subst k
        rfl

theorem dfs_jump (a u g n k x y : ℕ) (hn : n ≤ 381) (hk : k ≤ n)
    (hx : x % 2^n < 2^k) :
    dfs a u g n x y = dfs a u g k (x % 2^n) (y &&& chainMask k) := by
  calc
    dfs a u g n x y = dfs a u g n (x % 2^n) y :=
      dfs_congr a u g n hn _ _ _ _
        (fun i hi => by simp [Nat.testBit_mod_two_pow, hi]) (fun _ _ => rfl)
    _ = dfs a u g k (x % 2^n) y := dfs_drop a u g n k _ _ hk hx
    _ = dfs a u g k (x % 2^n) (y &&& chainMask k) :=
      dfs_congr a u g k (by omega) _ _ _ _ (fun _ _ => rfl)
        (fun i hi => by simp [Nat.testBit_and, hi])

def memoBounds (p n x y kl kr xl yl xr yr : ℕ) : Bool :=
  p == n+1 && n < 381 && kl ≤ n && kr ≤ n && x.testBit n &&
    xl == x % 2^n && yl == (y &&& chainMask kl) &&
    xr == (x ||| khMask n) % 2^n && yr == ((y ||| kcMask n) &&& chainMask kr) &&
    xl < 2^kl && xr < 2^kr

theorem memoBounds_sound (p n x y kl kr xl yl xr yr : ℕ)
    (h : memoBounds p n x y kl kr xl yl xr yr = true) :
    p = n+1 ∧ n < 381 ∧ kl ≤ n ∧ kr ≤ n ∧ x.testBit n = true ∧
      xl = x % 2^n ∧ yl = (y &&& chainMask kl) ∧
      xr = (x ||| khMask n) % 2^n ∧ yr = ((y ||| kcMask n) &&& chainMask kr) ∧
      xl < 2^kl ∧ xr < 2^kr := by
  simpa only [memoBounds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    and_assoc] using h

theorem dfs_memo_step (m a g p n x y kl kr xl yl xr yr l r v : ℕ)
    (bounds : memoBounds p n x y kl kr xl yl xr yr = true)
    (left : dfs a 1 g kl xl yl % m = l)
    (right : dfs a 1 g kr xr yr % m = r)
    (arithmetic : (l + a * newW g y n * r) % m = v) :
    dfs a 1 g p x y % m = v := by
  obtain ⟨hp, hn, hkl, hkr, hb, hxl, hyl, hxr, hyr, hl, hr⟩ :=
    memoBounds_sound p n x y kl kr xl yl xr yr bounds
  subst p xl yl xr yr
  simp only [dfs, hb, ↓reduceIte, one_mul]
  rw [dfs_jump a 1 g n kl x y (by omega) hkl hl,
      dfs_jump a 1 g n kr (x ||| khMask n) (y ||| kcMask n) (by omega) hkr hr]
  calc
    _ = (l + a * newW g y n * r) % m := by
      simp only [Nat.add_mod, Nat.mul_mod, left, right, Nat.mod_mod]
    _ = v := arithmetic

structure DfsMemoKey where
  h : Nat
  c : Nat
deriving BEq

instance : Hashable DfsMemoKey where
  hash k := mixHash (mixHash (mixHash (mixHash (mixHash (mixHash (UInt64.ofNat k.h)
    (UInt64.ofNat (k.h >>> 64)))
    (UInt64.ofNat (k.h >>> 128)))
    (UInt64.ofNat (k.h >>> 192)))
    (UInt64.ofNat (k.h >>> 256)))
    (UInt64.ofNat (k.h >>> 320)))
    (UInt64.ofNat k.c)

theorem dfs_memo_h_congr (m a g n h h' c v : Nat) (hh : h = h')
    (proof : dfs a 1 g n h' c % m = v) : dfs a 1 g n h c % m = v := by
  subst h
  exact proof

open Lean Meta Elab Tactic in
def memoMaskExpr (h : Nat) : Expr :=
  if h == 0 then mkNatLit 0 else
    mkApp2 (mkConst ``Nat.shiftRight)
      (mkRawNatLit ((h <<< 64) + (hash (DfsMemoKey.mk h 0)).toNat)) (mkNatLit 64)

open Lean Meta Elab Tactic in
structure DfsMemoState where
  cache : Std.HashMap DfsMemoKey (Nat × Lean.Name) := {}
  entries : Nat := 0

open Lean Meta Elab Tactic in
partial def buildDfsMemo (m a g : Nat) (h c : Nat) :
    StateRefT DfsMemoState MetaM (Nat × Expr) := do
  if h == 0 then
    let v := 1 % m
    return (v, ← mkEqRefl (mkRawNatLit v))
  let n := h.log2 + 1
  let c := c &&& chainMask n
  if let some (v, name) := (← get).cache[DfsMemoKey.mk h c]? then
    return (v, mkConst name)
  let j := n - 1
  let lh := h % 2^j
  let rh := (h ||| khMask j) % 2^j
  let kl := if lh == 0 then 0 else lh.log2 + 1
  let kr := if rh == 0 then 0 else rh.log2 + 1
  let lc := c &&& chainMask kl
  let rc := (c ||| kcMask j) &&& chainMask kr
  let (l, lp) ← buildDfsMemo m a g lh c
  let (r, rp) ← buildDfsMemo m a g rh (c ||| kcMask j)
  let v := (l + a * newW g c j * r) % m
  -- A distinct low word gives each large literal a useful expression hash.
  -- Right-shifting removes it, so the kernel checks exactly the same Nat.
  let tag := (← get).entries + 1
  let ve := mkApp2 (mkConst ``Nat.shiftRight)
    (mkRawNatLit ((v <<< 64) + tag)) (mkNatLit 64)
  let le := (← inferType lp).getAppArgs[2]!
  let re := (← inferType rp).getAppArgs[2]!
  let args := (#[m,a,g,n,j,h,c,kl,kr,lh,lc,rh,rc].map mkNatLit)
    |>.set! 5 (memoMaskExpr h) |>.set! 9 (memoMaskExpr lh) |>.set! 11 (memoMaskExpr rh)
  let step := mkAppN (mkConst ``dfs_memo_step) (args ++ #[le,re,ve])
  let bp ← mkEqRefl (mkConst ``Bool.true)
  let ap ← mkEqRefl ve
  let proof := mkAppN step #[bp,lp,rp,ap]
  -- Preserve the helper's exact expression syntax. Rebuilding its remainder
  -- with `Nat.mod` would mismatch the elaborated `%` notation and can force
  -- the kernel to unfold a closed `dfs` while comparing premise types.
  let type ← inferType proof
  let name ← mkAuxDeclName (kind := `_dfs_memo)
  addDecl (.thmDecl {name := name, levelParams := [], type := type, value := proof})
  modify fun s => {cache := s.cache.insert ⟨h,c⟩ (v,name), entries := s.entries+1}
  return (v,mkConst name)

open Lean Meta Elab Tactic in
elab "memo_count" m:num a:num g:num h:num : tactic => do
  let ((_, proof), _) ← withOptions (Elab.async.set · false) do
    (buildDfsMemo m.getNat a.getNat g.getNat h.getNat 0).run {}
  let rhs := (← inferType proof).getAppArgs[2]!
  let heq ← mkEqRefl (mkRawNatLit h.getNat)
  let n := if h.getNat == 0 then 0 else h.getNat.log2 + 1
  let bridge := mkAppN (mkConst ``dfs_memo_h_congr)
    #[mkNatLit m.getNat, mkNatLit a.getNat, mkNatLit g.getNat, mkNatLit n,
      mkNatLit h.getNat, memoMaskExpr h.getNat, mkNatLit 0, rhs, heq, proof]
  closeMainGoalUsing `memo_count fun _ _ => pure bridge


/-! ## Structural disclosure bound -/

theorem shapeWords_le : ∀ E ∈ validShapes, shapeWords E ≤ 42 := by
  classical
  intro E hE
  let needed : Finset Kid := Finset.univ.filter (Needed E)
  have hcard : needed.card = (neededH E).card + (neededC E).card := by
    have heq : needed = (neededH E).image Kid.h ∪ (neededC E).image Kid.c := by
      ext x
      cases x <;> simp [needed]
    have hd : Disjoint ((neededH E).image Kid.h) ((neededC E).image Kid.c) := by
      simp [Finset.disjoint_left]
    rw [heq, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (fun _ _ h => Kid.h.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => Kid.c.inj h)]
  have hinj : Function.Injective (fun j : Fin 381 => kid j 2) := by
    intro j k h
    exact ((kid_eq_kid_excl_iff j k 2).1 h).1
  have hsub : ((Finset.univ \ E).image fun j => kid j 2) ⊆
      (Finset.univ \ needed) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj ⊢
    simpa [needed, needed_kid_excl_iff] using hj
  have bound := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_sdiff_of_subset (Finset.subset_univ E),
    Finset.card_sdiff_of_subset (Finset.subset_univ needed)] at bound
  have cardK : Fintype.card Kid = 423 := by decide
  simp only [Finset.card_univ, Fintype.card_fin, cardK, hcard] at bound
  have hv : E ⊆ neededH E := (mem_validShapes E).1 hE
  have hEc := Finset.card_le_card hv
  have hNc : needed.card ≤ 423 := by
    simpa only [Finset.card_univ, cardK] using
      Finset.card_le_card (Finset.subset_univ needed)
  rw [hcard] at hNc
  rw [shapeWords, Finset.card_sdiff_of_subset hv]
  omega


/-! ## Base-`B` digit counting -/

/-- Digit `n` of `∑ B ^ e x` counts the elements with exponent `n`, provided
the finset has fewer than `B` elements. -/
theorem digit_sum_pow {ι : Type*} (T : Finset ι) (e : ι → ℕ) {B : ℕ} (n : ℕ)
    (hB : T.card < B) :
    (∑ x ∈ T, B ^ e x) / B ^ n % B = (T.filter fun x => e x = n).card := by
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  let lo : ι → ℕ := fun x => if e x < n then B ^ e x else 0
  let mid : ι → ℕ := fun x => if e x = n then 1 else 0
  let hi : ι → ℕ := fun x => if n < e x then B ^ (e x - n - 1) else 0
  have hpt : ∀ x, B ^ e x = lo x + B ^ n * (mid x + B * hi x) := by
    intro x
    rcases lt_trichotomy (e x) n with h | h | h
    · simp [lo, mid, hi, h, h.ne, not_lt.2 h.le]
    · simp [lo, mid, hi, h]
    · have h1 : ¬ e x < n := by omega
      have h2 : e x ≠ n := by omega
      simp only [lo, mid, hi, h1, h2, h, if_false, if_true, zero_add]
      rw [← mul_assoc, ← pow_succ, ← pow_add]
      congr 1
      omega
  have hsum : ∑ x ∈ T, B ^ e x =
      (∑ x ∈ T, lo x) + B ^ n * ((∑ x ∈ T, mid x) + B * ∑ x ∈ T, hi x) := by
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmid : ∑ x ∈ T, mid x = (T.filter fun x => e x = n).card := by
    simp only [mid]
    rw [Finset.sum_boole]
    simp
  have hlo : ∑ x ∈ T, lo x < B ^ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : ∑ x ∈ T, lo x = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [lo]
      rw [this]
      simp
    · have hle : ∀ x ∈ T, lo x ≤ B ^ (n - 1) := by
        intro x _
        simp only [lo]
        split_ifs with h
        · exact Nat.pow_le_pow_right hB0 (by omega)
        · exact Nat.zero_le _
      calc ∑ x ∈ T, lo x ≤ T.card * B ^ (n - 1) := by
            simpa using Finset.sum_le_sum hle
        _ < B * B ^ (n - 1) :=
            Nat.mul_lt_mul_of_pos_right hB (pow_pos hB0 _)
        _ = B ^ n := by
            rw [← pow_succ']
            congr 1
            omega
  have hmidB : (T.filter fun x => e x = n).card < B :=
    lt_of_le_of_lt (Finset.card_filter_le _ _) hB
  rw [hsum, Nat.add_mul_div_left _ _ (pow_pos hB0 _),
    Nat.div_eq_of_lt hlo, zero_add, hmid, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hmidB]

/-- A shape discloses a word: a top when nothing is expanded, else the
exclusive kid of the lowest expanded node. -/
theorem shapeWords_pos : ∀ E ∈ validShapes, 1 ≤ shapeWords E := by
  intro E _
  unfold shapeWords
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h : (351 : Fin 381) ∈ neededH ∅ \ ∅ := by simp [neededH, topSet]
    have := Finset.card_pos.2 ⟨_, h⟩
    omega
  · have he : E.min' hne ∈ E := E.min'_mem hne
    cases hk : kid (E.min' hne) 2 with
    | c k =>
        have h : k ∈ neededC E := (mem_neededC E k).2 (Or.inr ⟨_, he, 2, hk⟩)
        have := Finset.card_pos.2 ⟨k, h⟩
        omega
    | h j =>
        have hjE : j ∉ E := fun h => absurd (E.min'_le j h) (not_le.2 (kid_h_lt hk))
        have h : j ∈ neededH E \ E :=
          Finset.mem_sdiff.2 ⟨(mem_neededH E j).2 (Or.inr ⟨_, he, 2, hk⟩), hjE⟩
        have := Finset.card_pos.2 ⟨j, h⟩
        omega

/-! ## Per-block and full choices -/

/-- A block choice: expanded hash nodes and one position per local chain. -/
abbrev Local := Finset (Fin 381) × (Fin 42 → Fin 25)

def localWords (v : Local) : ℕ := shapeWords v.1

def localChainCost (v : Local) : ℕ := ∑ k ∈ neededC v.1, (24 - (v.2 k).val)

/-- Block reconstruction cost: one compression per expanded hash node plus
the walked chain suffixes. -/
def localCost (v : Local) : ℕ := v.1.card + localChainCost v

/-- Allowed positions: free on needed chains, fixed to `24` elsewhere. -/
def posSet (E : Finset (Fin 381)) (k : Fin 42) : Finset (Fin 25) :=
  if k ∈ neededC E then Finset.univ else {24}

def localSet : Finset Local :=
  (validShapes.sigma fun E => Fintype.piFinset (posSet E)).map
    (Equiv.sigmaEquivProd _ _).toEmbedding

attribute [irreducible] localSet

theorem mem_localSet (v : Local) : v ∈ localSet ↔
    ShapeValid v.1 ∧ ∀ k, k ∉ neededC v.1 → v.2 k = 24 := by
  rw [localSet]
  constructor
  · intro h
    obtain ⟨⟨E, p⟩, hx, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨hE, hp⟩ := Finset.mem_sigma.1 hx
    refine ⟨(mem_validShapes E).1 hE, fun k hk => ?_⟩
    have := Fintype.mem_piFinset.1 hp k
    have hk' : ¬ Needed E (.c k) := by simpa using hk
    simpa [posSet, hk'] using this
  · rintro ⟨hE, hp⟩
    refine Finset.mem_map.2 ⟨⟨v.1, v.2⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
    · exact (mem_validShapes _).2 hE
    · refine Fintype.mem_piFinset.2 fun k => ?_
      by_cases hk : k ∈ neededC v.1
      · simp [posSet, hk]
      · simp [posSet, hk, hp k hk]

/-- A full choice: one block choice per block. -/
abbrev Choice := Fin 1 → Local

def choiceCost (c : Choice) : ℕ := ∑ b, localCost (c b)

def choiceWords (c : Choice) : ℕ := ∑ b, localWords (c b)

/-- Root cost plus the block costs. -/
def reconstructionCost (c : Choice) : ℕ := 1 + choiceCost c

def choiceTuples : Finset Choice := Fintype.piFinset fun _ : Fin 1 => localSet

theorem mem_choiceTuples (c : Choice) : c ∈ choiceTuples ↔ ∀ b, c b ∈ localSet := by
  rw [choiceTuples, Fintype.mem_piFinset]

/-- The supported layer: valid blocks and in-graph cost exactly 82. -/
def supportedChoices : Finset Choice :=
  choiceTuples.filter fun c => choiceCost c = 82

attribute [irreducible] supportedChoices

theorem mem_supportedChoices (c : Choice) : c ∈ supportedChoices ↔
    (∀ b, c b ∈ localSet) ∧ choiceCost c = 82 := by
  rw [supportedChoices, Finset.mem_filter, mem_choiceTuples]

theorem shapeValid_of_supported {c : Choice} (hc : c ∈ supportedChoices) (b : Fin 1) :
    ShapeValid (c b).1 :=
  ((mem_localSet _).1 (((mem_supportedChoices c).1 hc).1 b)).1

theorem canonical_of_supported {c : Choice} (hc : c ∈ supportedChoices) (b : Fin 1)
    (k : Fin 42) (hk : k ∉ neededC (c b).1) : (c b).2 k = 24 :=
  ((mem_localSet _).1 (((mem_supportedChoices c).1 hc).1 b)).2 k hk

theorem reconstructionCost_eq {c : Choice} (hc : c ∈ supportedChoices) :
    reconstructionCost c = 83 := by
  rw [reconstructionCost, ((mem_supportedChoices c).1 hc).2]

theorem choiceWords_le {c : Choice} (hc : c ∈ supportedChoices) : choiceWords c ≤ 42 := by
  have h : ∀ b, localWords (c b) ≤ 42 := fun b =>
    shapeWords_le _ ((mem_validShapes _).2 (shapeValid_of_supported hc b))
  calc choiceWords c ≤ ∑ _b : Fin 1, 42 := Finset.sum_le_sum fun b _ => h b
    _ = 42 := by simp

/-! ## Cost generating number -/

/-- Digit base exceeds the proved bound on all canonical choices of cost at most 82. -/
def digitBase : ℕ := 2 ^ 111

attribute [irreducible] digitBase

def blockGen : ℕ := ∑ v ∈ localSet, digitBase ^ localCost v

attribute [irreducible] blockGen

/-- Generating number of one needed chain: positions `24 - t` steps deep. -/
def chainGen : ℕ := ∑ t : Fin 25, digitBase ^ (24 - t.val)

theorem blockGen_eq : blockGen = dfs digitBase 1 chainGen 381 topMask 0 := by
  rw [← sum_validShapes_eq_dfs]
  unfold blockGen localSet
  rw [Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun E _ => ?_
  have hfac : ∀ p : Fin 42 → Fin 25,
      digitBase ^ localCost ((Equiv.sigmaEquivProd _ _).toEmbedding ⟨E, p⟩) =
        digitBase ^ E.card *
          ∏ k : Fin 42, (if k ∈ neededC E then digitBase ^ (24 - (p k).val) else 1) := by
    intro p
    simp only [Equiv.toEmbedding_apply, Equiv.sigmaEquivProd_apply, localCost,
      localChainCost]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [Finset.sum_congr rfl fun p _ => hfac p, ← Finset.mul_sum, one_pow, mul_one]
  congr 1
  refine (Finset.prod_univ_sum (posSet E) fun k (t : Fin 25) =>
    if k ∈ neededC E then digitBase ^ (24 - t.val) else 1).symm.trans ?_
  rw [← Finset.prod_const, show (∏ _k ∈ neededC E, chainGen) =
    ∏ k : Fin 42, (if k ∈ neededC E then chainGen else 1) by
      rw [Finset.prod_ite_mem, Finset.univ_inter]]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ neededC E
  · simp [posSet, hk, chainGen]
  · simp [posSet, hk]

theorem card_localSet_eq_dfs : localSet.card = dfs 1 1 25 381 topMask 0 := by
  rw [← sum_validShapes_eq_dfs]
  unfold localSet
  rw [Finset.card_map, Finset.card_sigma]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Fintype.card_piFinset]
  have hpos : ∀ k, (posSet E k).card = if k ∈ neededC E then 25 else 1 := by
    intro k
    by_cases hk : k ∈ neededC E <;> simp [posSet, hk]
  simp_rw [hpos]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  simp


def pathCode15 (b : Fin 15 → Bool) (p : Fin 25) : Nat :=
  (List.ofFn b).countP id + (24 - p.val)

def pathValid15 (n : Fin 16) (b : Fin 15 → Bool) (p : Fin 25) : Prop :=
  (∀ i, n.val ≤ i.val → b i = false) ∧
  (∀ i : Fin 14, i.val + 1 < n.val → b i.castSucc = true → b i.succ = true) ∧
  (0 < n.val → b 0 = false → p = 24)

instance (n b p) : Decidable (pathValid15 n b p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Flags of a path of length `n` whose depths `m, …, n - 1` are expanded. -/
def pathFlags15 (n m : Nat) : Fin 15 → Bool := fun i => decide (m ≤ i.val ∧ i.val < n)

/-- Valid flags are a suffix of the path: expansion goes through the exclusive
kids, so an expanded depth forces every shallower depth. -/
theorem pathFlags15_exists (n : Fin 16) (b : Fin 15 → Bool)
    (h1 : ∀ i : Fin 15, n.val ≤ i.val → b i = false)
    (h2 : ∀ i : Fin 14, i.val + 1 < n.val → b i.castSucc = true → b i.succ = true) :
    ∃ m, m ≤ n.val ∧ b = pathFlags15 n.val m := by
  classical
  have hex : ∃ x : Nat, n.val ≤ x ∨ ∃ h : x < 15, b ⟨x, h⟩ = true := ⟨n.val, Or.inl le_rfl⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ x, x < Nat.find hex → ¬ (n.val ≤ x ∨ ∃ h : x < 15, b ⟨x, h⟩ = true) :=
    fun x hx => Nat.find_min hex hx
  have hle : Nat.find hex ≤ n.val := Nat.find_min' hex (Or.inl le_rfl)
  refine ⟨Nat.find hex, hle, ?_⟩
  generalize Nat.find hex = m at hspec hmin hle
  have hup : ∀ d : Nat, ∀ hd : m + d < 15, m + d < n.val → b ⟨m + d, hd⟩ = true := by
    intro d
    induction d with
    | zero =>
        intro hd hlt
        rcases hspec with h | ⟨h, hb⟩
        · omega
        · exact hb
    | succ d ih =>
        intro hd hlt
        have h0 := ih (by omega) (by omega)
        exact h2 ⟨m + d, by omega⟩ (by simp only; omega) h0
  funext i
  simp only [pathFlags15]
  by_cases hi : i.val < m
  · have := hmin i.val hi
    have hb : b i = false := by
      cases hbi : b i
      · rfl
      · exact absurd (Or.inr ⟨i.isLt, hbi⟩) this
    simp [hb, Nat.not_le.mpr hi]
  · by_cases hn : i.val < n.val
    · have := hup (i.val - m) (by omega) (by omega)
      have e : (⟨m + (i.val - m), by omega⟩ : Fin 15) = i := Fin.ext (by simp; omega)
      rw [e] at this
      simp [this]
      omega
    · have := h1 i (by omega)
      simp [this]
      omega

theorem pathCode15_flags : ∀ n m : Fin 16, ∀ p : Fin 25, m.val ≤ n.val →
    (0 < n.val → 0 < m.val → p = 24) →
    pathCode15 (pathFlags15 n.val m.val) p < n.val + 25 ∧
    (∀ i : Fin 15, pathFlags15 n.val m.val i =
      decide (i.val < n.val ∧ n.val ≤ pathCode15 (pathFlags15 n.val m.val) p + i.val)) ∧
    p.val = 24 - (pathCode15 (pathFlags15 n.val m.val) p - n.val) := by
  decide +kernel

theorem pathCode15_decode : ∀ n b p, pathValid15 n b p →
    pathCode15 b p < n.val + 25 ∧
    (∀ i : Fin 15, b i = decide (i.val < n.val ∧ n.val ≤ pathCode15 b p + i.val)) ∧
    p.val = 24 - (pathCode15 b p - n.val) := by
  intro n b p ⟨h1, h2, h3⟩
  obtain ⟨m, hmn, rfl⟩ := pathFlags15_exists n b h1 h2
  refine pathCode15_flags n ⟨m, by omega⟩ p hmn (fun hn hm0 => h3 hn ?_)
  have hm0' : 0 < m := hm0
  simp only [pathFlags15]
  exact decide_eq_false (fun h => by
    have := h.1
    simp at this
    omega)

def privatePathLen : Fin 42 → Fin 16 := ![15, 14, 13, 15, 13, 14, 14, 13, 13, 13, 14, 13, 12, 13, 13, 11, 12, 12, 12, 11, 11, 10, 10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 0]
def privatePathAt : Fin 42 → Fin 15 → Fin 381 := ![
  ![366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380],
  ![352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 0],
  ![339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 0, 0],
  ![324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338],
  ![311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 0, 0],
  ![297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 0],
  ![283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 0],
  ![270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 0, 0],
  ![257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 0, 0],
  ![244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 0, 0],
  ![230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 0],
  ![217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 0, 0],
  ![205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 0, 0, 0],
  ![192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 0, 0],
  ![179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 0, 0],
  ![168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 0, 0, 0, 0],
  ![156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 0, 0, 0],
  ![144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 0, 0, 0],
  ![132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 0, 0, 0],
  ![121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 0, 0, 0, 0],
  ![110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 0, 0, 0, 0],
  ![100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 0, 0, 0, 0, 0],
  ![90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 0, 0, 0, 0, 0],
  ![81, 82, 83, 84, 85, 86, 87, 88, 89, 0, 0, 0, 0, 0, 0],
  ![72, 73, 74, 75, 76, 77, 78, 79, 80, 0, 0, 0, 0, 0, 0],
  ![64, 65, 66, 67, 68, 69, 70, 71, 0, 0, 0, 0, 0, 0, 0],
  ![56, 57, 58, 59, 60, 61, 62, 63, 0, 0, 0, 0, 0, 0, 0],
  ![49, 50, 51, 52, 53, 54, 55, 0, 0, 0, 0, 0, 0, 0, 0],
  ![42, 43, 44, 45, 46, 47, 48, 0, 0, 0, 0, 0, 0, 0, 0],
  ![36, 37, 38, 39, 40, 41, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![30, 31, 32, 33, 34, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![25, 26, 27, 28, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![20, 21, 22, 23, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![16, 17, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![9, 10, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def privatePathIndex : Fin 381 → Fin 42 := fun j => privatePathIndexRow j.val
def privatePathDepth : Fin 381 → Fin 15 := fun j => privatePathDepthRow j.val

theorem privatePath_cover (j : Fin 381) :
    (privatePathDepth j).val < (privatePathLen (privatePathIndex j)).val ∧
    privatePathAt (privatePathIndex j) (privatePathDepth j) = j := by
  revert j
  decide +kernel

theorem privatePath_base (k : Fin 42) (h : 0 < (privatePathLen k).val) :
    kid (privatePathAt k 0) 2 = .c k := by
  revert k
  decide +kernel

theorem privatePath_next (k : Fin 42) (i : Fin 14)
    (h : i.val + 1 < (privatePathLen k).val) :
    kid (privatePathAt k i.succ) 2 = .h (privatePathAt k i.castSucc) := by
  revert k i
  decide +kernel

def localPathFlags (v : Local) (k : Fin 42) : Fin 15 → Bool := fun i =>
  decide (i.val < (privatePathLen k).val ∧ privatePathAt k i ∈ v.1)

theorem localPath_valid (v : Local) (hv : v ∈ localSet) (k : Fin 42) :
    pathValid15 (privatePathLen k) (localPathFlags v k) (v.2 k) := by
  obtain ⟨hs, hp⟩ := (mem_localSet v).1 hv
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp [localPathFlags, show ¬ i.val < (privatePathLen k).val by omega]
  · intro i hi hb
    have hc : privatePathAt k i.castSucc ∈ v.1 := (of_decide_eq_true hb).2
    have hn := (mem_neededH v.1 _).1 (hs hc)
    have hparent : privatePathAt k i.succ ∈ v.1 :=
      (needed_kid_excl_iff v.1 _).1 (by rwa [privatePath_next k i hi])
    exact decide_eq_true (show i.succ.val < (privatePathLen k).val ∧
      privatePathAt k i.succ ∈ v.1 from ⟨hi, hparent⟩)
  · intro hi hb
    apply hp k
    intro hn
    have hparent : privatePathAt k 0 ∈ v.1 :=
      (needed_kid_excl_iff v.1 _).1 (by
        rw [privatePath_base k hi]
        exact (mem_neededC v.1 k).1 hn)
    have htrue : localPathFlags v k 0 = true := by simp [localPathFlags, hi, hparent]
    rw [hb] at htrue
    contradiction

def localPathCode (v : Local) (k : Fin 42) : Nat :=
  pathCode15 (localPathFlags v k) (v.2 k)

theorem localPathCode_injective {v w : Local} (hv : v ∈ localSet) (hw : w ∈ localSet)
    (hc : localPathCode v = localPathCode w) : v = w := by
  have hcode (k : Fin 42) : pathCode15 (localPathFlags v k) (v.2 k) =
      pathCode15 (localPathFlags w k) (w.2 k) := congrFun hc k
  have hdv (k : Fin 42) := pathCode15_decode _ _ _ (localPath_valid v hv k)
  have hdw (k : Fin 42) := pathCode15_decode _ _ _ (localPath_valid w hw k)
  apply Prod.ext
  · ext j
    obtain ⟨hdepth, hslot⟩ := privatePath_cover j
    have hb : localPathFlags v (privatePathIndex j) (privatePathDepth j) =
        localPathFlags w (privatePathIndex j) (privatePathDepth j) := by
      rw [(hdv _).2.1, (hdw _).2.1, hcode]
    simpa [localPathFlags, hdepth, hslot] using hb
  · funext k
    apply Fin.ext
    rw [(hdv k).2.2, (hdw k).2.2, hcode]

def pathPopulationBound : Nat := ∏ k : Fin 42, ((privatePathLen k).val + 25)

theorem card_localSet_path_le : localSet.card ≤ pathPopulationBound := by
  classical
  let f : ↥localSet → (k : Fin 42) → Fin ((privatePathLen k).val + 25) := fun v k =>
    ⟨localPathCode v.val k, (pathCode15_decode _ _ _ (localPath_valid v.val v.property k)).1⟩
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply localPathCode_injective v.property w.property
    funext k
    exact congrArg Fin.val (congrFun h k)
  calc
    localSet.card = Fintype.card ↥localSet := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((k : Fin 42) → Fin ((privatePathLen k).val + 25)) :=
      Fintype.card_le_of_injective f hf
    _ = pathPopulationBound := by simp [pathPopulationBound, Fintype.card_pi]

theorem pathPopulationBound_eq : pathPopulationBound =
    15612610672838792901284756482533487573926808561439578521600000000 := by
  decide +kernel


theorem privatePath_inverse (k : Fin 42) (i : Fin 15)
    (h : i.val < (privatePathLen k).val) :
    privatePathIndex (privatePathAt k i) = k ∧
    privatePathDepth (privatePathAt k i) = i := by
  revert k i
  decide +kernel


theorem privatePath_sum (f : Fin 381 → Nat) :
    (∑ k : Fin 42, ∑ i : Fin 15,
      if i.val < (privatePathLen k).val then f (privatePathAt k i) else 0) = ∑ j, f j := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => privatePathAt p.1 p.2)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro p hp q hq he
    have hp' := privatePath_inverse p.1 p.2 (Finset.mem_filter.1 hp).2
    have hq' := privatePath_inverse q.1 q.2 (Finset.mem_filter.1 hq).2
    apply Prod.ext
    · exact hp'.1.symm.trans ((congrArg privatePathIndex he).trans hq'.1)
    · exact hp'.2.symm.trans ((congrArg privatePathDepth he).trans hq'.2)
  · intro j _
    exact ⟨(privatePathIndex j, privatePathDepth j),
      Finset.mem_filter.2 ⟨by simp, (privatePath_cover j).1⟩, (privatePath_cover j).2⟩


theorem localPathFlags_count (v : Local) :
    (∑ k : Fin 42, (List.ofFn (localPathFlags v k)).countP id) = v.1.card := by
  have h (b : Fin 15 → Bool) : (List.ofFn b).countP id =
      ∑ i : Fin 15, if b i then 1 else 0 := by
    have hc (l : List Bool) : l.countP id = (l.map fun b => if b then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons b l ih => cases b <;> simp [ih, Nat.add_comm]
    rw [hc, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [h, localPathFlags, decide_eq_true_eq]
  have hs := privatePath_sum (fun j => if j ∈ v.1 then 1 else 0)
  convert hs.trans (by simp : (∑ j : Fin 381, if j ∈ v.1 then 1 else 0) = v.1.card) using 1
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp_all


theorem localPathCode_sum (v : Local) (hv : v ∈ localSet) :
    (∑ k : Fin 42, localPathCode v k) = localCost v := by
  have ht : (∑ k ∈ neededC v.1, (24 - (v.2 k).val)) =
      ∑ k : Fin 42, (24 - (v.2 k).val) := by
    apply Finset.sum_subset (Finset.subset_univ (neededC v.1))
    intro k _ hk
    rw [((mem_localSet v).1 hv).2 k hk]
    rfl
  calc
    (∑ k : Fin 42, localPathCode v k) =
        (∑ k : Fin 42, (List.ofFn (localPathFlags v k)).countP id) +
        ∑ k : Fin 42, (24 - (v.2 k).val) := Finset.sum_add_distrib
    _ = v.1.card + ∑ k ∈ neededC v.1, (24 - (v.2 k).val) := by
      rw [localPathFlags_count, ← ht]
    _ = localCost v := rfl


-- Generic stars-and-bars bound, with one slack coordinate for sum ≤ r.
theorem card_cost_layer_le {α : Type*} (T : Finset α) (z : α → Fin 42 → Nat)
    (cost : α → Nat) (r : Nat)
    (hinj : ∀ v ∈ T, ∀ w ∈ T, z v = z w → v = w)
    (hsum : ∀ v ∈ T, ∑ k, z v k = cost v) :
    (T.filter fun v => cost v ≤ r).card ≤ (42 + r).choose r := by
  classical
  let S := T.filter fun v => cost v ≤ r
  let z' (v : ↥S) : Fin 43 → Nat := Fin.cons (r - cost v.val) (z v.val)
  let f (v : ↥S) : Fin 43 →₀ Nat := Finsupp.equivFunOnFinite.symm (z' v)
  have hf (v : ↥S) : f v ∈ (Finset.univ : Finset (Fin 43)).finsuppAntidiag r := by
    apply Finset.mem_finsuppAntidiag.2
    refine ⟨?_, Finset.subset_univ _⟩
    change (∑ k, z' v k) = r
    rw [Fin.sum_cons, hsum v.val (Finset.mem_filter.1 v.property).1]
    exact Nat.sub_add_cancel (Finset.mem_filter.1 v.property).2
  have hi : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    apply hinj v.val (Finset.mem_filter.1 v.property).1 w.val (Finset.mem_filter.1 w.property).1
    funext k
    exact congrArg (fun p : Fin 43 →₀ Nat => p k.succ) h
  calc
    S.card = (S.attach.image f).card := by simp [Finset.card_image_of_injective _ hi]
    _ ≤ ((Finset.univ : Finset (Fin 43)).finsuppAntidiag r).card :=
      Finset.card_le_card (by intro x hx; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hx; exact hf v)
    _ = (42 + r).choose r := by
      rw [Finset.card_finsuppAntidiag_nat_eq_choose]
      simp only [Finset.card_univ, Fintype.card_fin]
      congr 1
      omega

theorem card_localSet_cost_le (r : Nat) :
    (localSet.filter fun v => localCost v ≤ r).card ≤ (42 + r).choose r :=
  card_cost_layer_le localSet localPathCode localCost r
    (fun _ hv _ hw h => localPathCode_injective hv hw h) localPathCode_sum

theorem card_choiceTuples_cost_le (r : Nat) :
    (choiceTuples.filter fun c => choiceCost c ≤ r).card ≤ (42 + r).choose r := by
  apply card_cost_layer_le choiceTuples (fun c => localPathCode (c 0)) choiceCost r
  · intro v hv w hw h
    have he : v 0 = w 0 := localPathCode_injective
      ((mem_choiceTuples v).1 hv 0) ((mem_choiceTuples w).1 hw 0) h
    funext b
    have hb : b = 0 := Subsingleton.elim _ _
    simpa [hb] using he
  · intro v hv
    simpa [choiceCost] using localPathCode_sum (v 0) ((mem_choiceTuples v).1 hv 0)

theorem card_choiceTuples_cost_lt_small :
    (choiceTuples.filter fun c => choiceCost c ≤ 82).card < 2^111 := by
  apply lt_of_le_of_lt (card_choiceTuples_cost_le 82)
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  decide +kernel


theorem card_localSet_le : localSet.card ≤ 2 ^ 381 * 25 ^ 42 := by
  have h := Finset.card_le_univ localSet
  simpa [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun] using h

theorem card_choiceTuples_cost_lt :
    (choiceTuples.filter fun c => choiceCost c ≤ 82).card < digitBase := by
  rw [digitBase]
  exact card_choiceTuples_cost_lt_small

theorem blockGen_pow :
    blockGen ^ 1 = ∑ c ∈ choiceTuples, digitBase ^ choiceCost c := by
  rw [blockGen, ← Fin.prod_const, Finset.prod_univ_sum, choiceTuples]
  exact Finset.sum_congr rfl fun c _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem digit_sum_pow_truncated {ι : Type*} (T : Finset ι) (e : ι → Nat)
    {B : Nat} (n : Nat) (hB : (T.filter fun x => e x ≤ n).card < B) :
    (∑ x ∈ T, B ^ e x) / B ^ n % B = (T.filter fun x => e x = n).card := by
  have hm : (∑ x ∈ T, B ^ e x) % B ^ (n+1) =
      (∑ x ∈ T.filter (fun x => e x ≤ n), B ^ e x) % B ^ (n+1) := by
    rw [Finset.sum_filter]
    conv_lhs => rw [Finset.sum_nat_mod]
    conv_rhs => rw [Finset.sum_nat_mod]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : e x ≤ n
    · simp [hx]
    · simp only [hx, if_false, Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow B (by omega))
  have hd := digit_sum_pow (T.filter fun x => e x ≤ n) e n hB
  rw [← Nat.mod_mul_right_div_self, ← pow_succ, hm,
    pow_succ, Nat.mod_mul_right_div_self, hd]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, and_assoc]
  exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩


theorem card_supportedChoices_eq_digit :
    supportedChoices.card = blockGen ^ 1 / digitBase ^ 82 % digitBase := by
  rw [blockGen_pow, digit_sum_pow_truncated _ _ _ card_choiceTuples_cost_lt, supportedChoices]

theorem digit_from_mod (x b d k y z : Nat) (hk : k = d + 1)
    (hm : x % b^k = y) (hy : y / b^d = z) :
    x^1 / b^d % b = z := by
  subst k
  rw [pow_one, ← Nat.mod_mul_right_div_self, ← pow_succ, hm]
  exact hy


theorem digitBase_exact : digitBase = 2596148429267413814265248164610048 := by
  rw [digitBase]
  decide +kernel

theorem digitMod_exact : digitBase ^ 83 = 24510380440836179026956737688548869385898448254776479188571588190665972822956737164150450354267335973625794882057983265228411976794174864655864632282941174899331463958802396621618762736094519107024738264995988900927457228604499630640393666369142277672818978314911972518523103782203505942620629404201349403306668175652488797079739689377453430638029125262938234677403733790176679864561913330605550414331041270371949979830247918320774616049454235169860644073301860113161023857741635706192929674083549548164423268603459483788650691364873378040236620589434965419582445494489711563477319473887815929523582144123096001876957255497065214621830590721025358500326965270194009711384353775989279723416548189518891769317351941955062113532874770296565598385557085714354406375911656632554531317019149692758306671919800222968898193725435948980261050925315962719517287474868970812369965012956169174282648234767025524689131138609857461789896084841878065877565489157791803125661927492991131582047937300930233218834901744549816304826237488996752232647883338705165176143848405055986850900408831730312162179280943933708370779547120878969031303766519941425377331575755881046949811479399141725998193826498248988214453941555203171446181330692707210943049557725555466875020189704900885318416950773838053616990621556462554436714057734335335658022679942785285742390166126177342827164826185851835758826331914207057742625458637142688509064700927912654080708366747896340924947462720785550735348416946142749570304557524408455909393393650701307991173009854961178262941602769565839296952962132458046579099251569659960461680996530758150320323957128765235307001771246165738692761673332130605944955022479821975459036049305937781763165014250969923977909992300086282458869267059134711644493572989352072690833181152651464779659363259252182698231630984819228806506489296814718961823348180249348380923486877045450178291022845905060162252754009919296959225979955233043954908485668271285407576397399209505606056151696146154404059311581780638881373098546018434408740483439758031565230259361410910991031179612068843509750644816390825174052746592832786327440850409297910839768954730642358714659503412361151904744665842732860635209905427149324936203509227958559378146018369132251181409894109149368323649639829750086697363418421576338175463385615014082641533371729191797547051701409318609314967818274832554421113955232185798749596369987852385778848498458722044474963115736728560634335859528402326108069206658214647595244301762514457635610497882785661160668329547325526841262560082126352493898085687233312595260986508237133624865716389378967920285426115345360538503624497100049215898014580596356443282782890159535131472641575851720663995341755663153275628415113768812384869360423327149397498223546559781800180975566367752192 := by
  rw [digitBase]
  decide +kernel

theorem chainGen_exact : chainGen = 8788372346144463110347539719818278287999105535016750545324410661246296886546677339504845164845647763307921604512700703091893715189175533602193656289476236430242469204778120668995288243324931643955004461461803433600806780893669755440859092104951635029554165430888810519375063116386915425619148249426455551327976632600679342385725697258794699770952593716892958883838009291196837790959626201800792608609845036039774463519513989080450751030760550462611814457154637935906535834675545605838268913947569526004054235242373322513972698632963543495541042432413289740679476719041879540872482729647184393630977588343545445836956854971128617827494847038659992176319242639755596104992054128767150083446317051104262319705139704069982281601321533995188982054012419522651018333350519671470799087024244906265476763484161 := by
  rw [chainGen, digitBase]
  decide +kernel

theorem blockGen_mod_exact : dfs digitBase 1 chainGen 381 topMask 0 %
    digitBase ^ 83 = 6328802924806072638276388927085011592557623685596705419587090369714776289995027159427854988852890056055056483295765800683674151213704675164875479028825749207765683544633795438373082840714884086808549500291188606530464877722723909289147013453185644777784774785813471561906793048494380659517253229086213957510039202104272556072369146912819966274823164634144946157859232045665892961665313372887925372704448748421417259860292953457667210672152905455985394627049849152993908230413830832297723329629674501235818354339026427638762215682354447513949364766575178262751517280329103602705309445282538819563740908024239364250976381959379054014075629587317796744258826626946199813147328975125067918126511178830247192441393730331683955760116557544910024126414271754303375336955001758560866445516402631111528379153034530586759043189912989295669808823791988926390765819628893772071592645987511075894592075061650865129685091217202884358599877045757266166750761076144835227496256526608638902602933891086725729249668106987892359816863662294619111639465629381232135830284907131499217674394487796288453048040687283455098308839794367002056951418252301196195932969219597496954093068852232671356542854400879775739398433317880591143626313482591685191445517206926614332554559731855774831442805208666941447792037828316768492553055062338885656290346683648467317209280995128091266406320694902527112934104629255764040195229329095312820663108070634807475658246420317259091387264018575791825268344945178624072682632189111815534493992483732035607561306957537513604342497043710172130013696628861320191325521057842271418142067728520816827974347841827265213450539623016379658154742639927086887661245075687695095180220736738675847289497235353141357288646820237309005617761446474965248375487307309622496533016844598988617377076371386386916826991388865555508860165841353876130341326103595336317691294559390073245530212606027396045629059129160096330163316895643759879607743677496308111837108616678777992781353941858977732294715219632174153494983559416154157630171113823915733670797628452962879952276560861559904377209051464556825312631694511110140781879635128386938703086788757305897032265237346529987371781026119665429152552915756000352583297060010488144517463471682350293252616774869361874203904303364690766119737335485856658082181294568035403046627691291882314287494085000814212280092740569037060487797181520696283637163026128381296125295454535355331925287474000613039832019626253750361663893450855097912636552381740323765326543702085329280128842638556459569235558254553508077789086780236845121126288308797898508415632877970118930820373037945475405878011206865201526535050645601854321200895622976014211852814083748953044704213983997134943252004825748580325261967828376946853365047999970977270299968460331941889 := by
  rw [digitMod_exact, chainGen_exact, digitBase_exact, topMask]
  memo_count 24510380440836179026956737688548869385898448254776479188571588190665972822956737164150450354267335973625794882057983265228411976794174864655864632282941174899331463958802396621618762736094519107024738264995988900927457228604499630640393666369142277672818978314911972518523103782203505942620629404201349403306668175652488797079739689377453430638029125262938234677403733790176679864561913330605550414331041270371949979830247918320774616049454235169860644073301860113161023857741635706192929674083549548164423268603459483788650691364873378040236620589434965419582445494489711563477319473887815929523582144123096001876957255497065214621830590721025358500326965270194009711384353775989279723416548189518891769317351941955062113532874770296565598385557085714354406375911656632554531317019149692758306671919800222968898193725435948980261050925315962719517287474868970812369965012956169174282648234767025524689131138609857461789896084841878065877565489157791803125661927492991131582047937300930233218834901744549816304826237488996752232647883338705165176143848405055986850900408831730312162179280943933708370779547120878969031303766519941425377331575755881046949811479399141725998193826498248988214453941555203171446181330692707210943049557725555466875020189704900885318416950773838053616990621556462554436714057734335335658022679942785285742390166126177342827164826185851835758826331914207057742625458637142688509064700927912654080708366747896340924947462720785550735348416946142749570304557524408455909393393650701307991173009854961178262941602769565839296952962132458046579099251569659960461680996530758150320323957128765235307001771246165738692761673332130605944955022479821975459036049305937781763165014250969923977909992300086282458869267059134711644493572989352072690833181152651464779659363259252182698231630984819228806506489296814718961823348180249348380923486877045450178291022845905060162252754009919296959225979955233043954908485668271285407576397399209505606056151696146154404059311581780638881373098546018434408740483439758031565230259361410910991031179612068843509750644816390825174052746592832786327440850409297910839768954730642358714659503412361151904744665842732860635209905427149324936203509227958559378146018369132251181409894109149368323649639829750086697363418421576338175463385615014082641533371729191797547051701409318609314967818274832554421113955232185798749596369987852385778848498458722044474963115736728560634335859528402326108069206658214647595244301762514457635610497882785661160668329547325526841262560082126352493898085687233312595260986508237133624865716389378967920285426115345360538503624497100049215898014580596356443282782890159535131472641575851720663995341755663153275628415113768812384869360423327149397498223546559781800180975566367752192 2596148429267413814265248164610048 8788372346144463110347539719818278287999105535016750545324410661246296886546677339504845164845647763307921604512700703091893715189175533602193656289476236430242469204778120668995288243324931643955004461461803433600806780893669755440859092104951635029554165430888810519375063116386915425619148249426455551327976632600679342385725697258794699770952593716892958883838009291196837790959626201800792608609845036039774463519513989080450751030760550462611814457154637935906535834675545605838268913947569526004054235242373322513972698632963543495541042432413289740679476719041879540872482729647184393630977588343545445836956854971128617827494847038659992176319242639755596104992054128767150083446317051104262319705139704069982281601321533995188982054012419522651018333350519671470799087024244906265476763484161 2462700545224300945410875492859714912206533607838785461319193218551624320181225082860552095438292646369162644422656

set_option maxRecDepth 100000 in
theorem blockGen_digit_exact :
    (dfs digitBase 1 chainGen 381 topMask 0) ^ 1 / digitBase ^ 82 % digitBase =
      670349112370520515301854212243411 := by
  refine digit_from_mod (dfs digitBase 1 chainGen 381 topMask 0) digitBase 82 83
    6328802924806072638276388927085011592557623685596705419587090369714776289995027159427854988852890056055056483295765800683674151213704675164875479028825749207765683544633795438373082840714884086808549500291188606530464877722723909289147013453185644777784774785813471561906793048494380659517253229086213957510039202104272556072369146912819966274823164634144946157859232045665892961665313372887925372704448748421417259860292953457667210672152905455985394627049849152993908230413830832297723329629674501235818354339026427638762215682354447513949364766575178262751517280329103602705309445282538819563740908024239364250976381959379054014075629587317796744258826626946199813147328975125067918126511178830247192441393730331683955760116557544910024126414271754303375336955001758560866445516402631111528379153034530586759043189912989295669808823791988926390765819628893772071592645987511075894592075061650865129685091217202884358599877045757266166750761076144835227496256526608638902602933891086725729249668106987892359816863662294619111639465629381232135830284907131499217674394487796288453048040687283455098308839794367002056951418252301196195932969219597496954093068852232671356542854400879775739398433317880591143626313482591685191445517206926614332554559731855774831442805208666941447792037828316768492553055062338885656290346683648467317209280995128091266406320694902527112934104629255764040195229329095312820663108070634807475658246420317259091387264018575791825268344945178624072682632189111815534493992483732035607561306957537513604342497043710172130013696628861320191325521057842271418142067728520816827974347841827265213450539623016379658154742639927086887661245075687695095180220736738675847289497235353141357288646820237309005617761446474965248375487307309622496533016844598988617377076371386386916826991388865555508860165841353876130341326103595336317691294559390073245530212606027396045629059129160096330163316895643759879607743677496308111837108616678777992781353941858977732294715219632174153494983559416154157630171113823915733670797628452962879952276560861559904377209051464556825312631694511110140781879635128386938703086788757305897032265237346529987371781026119665429152552915756000352583297060010488144517463471682350293252616774869361874203904303364690766119737335485856658082181294568035403046627691291882314287494085000814212280092740569037060487797181520696283637163026128381296125295454535355331925287474000613039832019626253750361663893450855097912636552381740323765326543702085329280128842638556459569235558254553508077789086780236845121126288308797898508415632877970118930820373037945475405878011206865201526535050645601854321200895622976014211852814083748953044704213983997134943252004825748580325261967828376946853365047999970977270299968460331941889 670349112370520515301854212243411 ?_ blockGen_mod_exact ?_
  · decide +kernel
  · rw [digitBase]
    decide +kernel

theorem card_supportedChoices :
    supportedChoices.card = 670349112370520515301854212243411 := by
  rw [card_supportedChoices_eq_digit, blockGen_eq, blockGen_digit_exact]

/-- The record's schedule class count. -/
def K91 : ℕ := 669050914044983893236792567684378

theorem K91_le_card_supportedChoices : K91 ≤ supportedChoices.card := by
  rw [card_supportedChoices, K91]
  norm_num

/-! ## Cut codec -/

/-- Disclosures of one block: needed unexpanded hash values and one value on
each needed chain. -/
def blockCut (b : Fin 1) (v : Local) : Finset Name :=
  (neededH v.1 \ v.1).image (Name.hv b) ∪
    (neededC v.1).image fun k => chainNode b k (v.2 k)

def cutOf (c : Choice) : Finset Name :=
  Finset.univ.biUnion fun b => blockCut b (c b)

theorem mem_cutOf (c : Choice) (n : Name) : n ∈ cutOf c ↔
    (∃ b j, j ∈ neededH (c b).1 ∧ j ∉ (c b).1 ∧ n = .hv b j) ∨
      ∃ b k, k ∈ neededC (c b).1 ∧ n = chainNode b k ((c b).2 k) := by
  simp only [cutOf, blockCut, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨b, ⟨j, ⟨hj, hjE⟩, rfl⟩ | ⟨k, hk, rfl⟩⟩
    · exact Or.inl ⟨b, j, hj, hjE, rfl⟩
    · exact Or.inr ⟨b, k, hk, rfl⟩
  · rintro (⟨b, j, hj, hjE, rfl⟩ | ⟨b, k, hk, rfl⟩)
    · exact ⟨b, Or.inl ⟨j, ⟨hj, hjE⟩, rfl⟩⟩
    · exact ⟨b, Or.inr ⟨k, hk, rfl⟩⟩

theorem hv_ne_chainNode (b b' : Fin 1) (j : Fin 381) (k : Fin 42) (p : Fin 25) :
    Name.hv b j ≠ chainNode b' k p := by
  unfold chainNode
  split_ifs <;> simp

@[simp] theorem hv_mem_cutOf (c : Choice) (b : Fin 1) (j : Fin 381) :
    Name.hv b j ∈ cutOf c ↔ j ∈ neededH (c b).1 ∧ j ∉ (c b).1 := by
  rw [mem_cutOf]
  constructor
  · rintro (⟨b', j', hj, hjE, h⟩ | ⟨b', k, _, h⟩)
    · obtain ⟨rfl, rfl⟩ := Name.hv.inj h
      exact ⟨hj, hjE⟩
    · exact absurd h (hv_ne_chainNode _ _ _ _ _)
  · rintro ⟨hj, hjE⟩
    exact Or.inl ⟨b, j, hj, hjE, rfl⟩

theorem chainNode_mem_cutOf (c : Choice) (b : Fin 1) (k : Fin 42) (p : Fin 25) :
    chainNode b k p ∈ cutOf c ↔ k ∈ neededC (c b).1 ∧ (c b).2 k = p := by
  rw [mem_cutOf]
  constructor
  · rintro (⟨b', j, _, _, h⟩ | ⟨b', k', hk, h⟩)
    · exact absurd h.symm (hv_ne_chainNode _ _ _ _ _)
    · obtain ⟨rfl, rfl, rfl⟩ := chainNode_pair_injective h
      exact ⟨hk, rfl⟩
  · rintro ⟨hk, rfl⟩
    exact Or.inr ⟨b, k, hk, rfl⟩

theorem cutOf_values (c : Choice) : ∀ n ∈ cutOf c, n.len = 129 := by
  intro n hn
  rcases (mem_cutOf c n).1 hn with ⟨b, j, _, _, rfl⟩ | ⟨b, k, _, rfl⟩
  · rfl
  · exact chainNode_len _ _ _

/-- The block of a disclosed value. -/
def Name.blk : Name → Option (Fin 1)
  | src b _ | ci b _ _ | ch b _ _ | cv b _ _ | hc b _ | hh b _ | hv b _ => some b
  | rc | rh => none

theorem blk_of_mem_blockCut {b : Fin 1} {v : Local} {n : Name} (h : n ∈ blockCut b v) :
    n.blk = some b := by
  simp only [blockCut, Finset.mem_union, Finset.mem_image] at h
  rcases h with ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
  · rfl
  · unfold chainNode
    split_ifs <;> rfl

theorem card_blockCut (b : Fin 1) (v : Local) : (blockCut b v).card = localWords v := by
  rw [blockCut, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective]
  · rfl
  · intro k k' h
    exact (chainNode_pair_injective h).2.1
  · intro j j' h
    exact (Name.hv.inj h).2
  · rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨k, _, h⟩ := Finset.mem_image.1 hn'
    exact hv_ne_chainNode _ _ _ _ _ h.symm

theorem card_cutOf (c : Choice) : (cutOf c).card = choiceWords c := by
  rw [cutOf, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun b _ => card_blockCut b (c b)
  · intro b _ b' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    have h := (blk_of_mem_blockCut hn).symm.trans (blk_of_mem_blockCut hn')
    exact hne (Option.some.inj h)

/-! ## Arbitrary class numbering -/

/-- Select the first `M` members of a finite family using only its canonical
finite equivalence. -/
def selectCut {family : Finset (Finset Name)} {M : ℕ} (hM : M ≤ family.card) :
    Fin M → Finset Name := fun i => family.equivFin.symm (Fin.castLE hM i)

theorem selectCut_mem {family : Finset (Finset Name)} {M : ℕ}
    (hM : M ≤ family.card) (i : Fin M) : selectCut hM i ∈ family :=
  (family.equivFin.symm (Fin.castLE hM i)).property

theorem selectCut_injective {family : Finset (Finset Name)} {M : ℕ}
    (hM : M ≤ family.card) : Function.Injective (selectCut hM) := by
  intro i j hij
  have hs : family.equivFin.symm (Fin.castLE hM i) =
      family.equivFin.symm (Fin.castLE hM j) := Subtype.ext hij
  have hf : Fin.castLE hM i = Fin.castLE hM j := family.equivFin.symm.injective hs
  have hv : i.val = j.val := by
    change (Fin.castLE hM i).val = (Fin.castLE hM j).val
    exact congrArg Fin.val hf
  exact Fin.ext hv

end OptimalOTS.WeightedConstruction.LongChain91
