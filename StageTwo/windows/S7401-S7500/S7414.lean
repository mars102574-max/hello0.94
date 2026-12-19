import Direct300.Schedule

namespace Direct300.S7414

def slice : Slice := ⟨25665950307, 25669256183, 86315415230, 86327059177, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206618 := by decide +kernel

def plan : Schedule 25665950307 25669256183 86315415230 86327059177 :=
  .leaf slice bounds.1

end Direct300.S7414
