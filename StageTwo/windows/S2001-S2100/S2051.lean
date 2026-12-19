import Direct300.Schedule

namespace Direct300.S2051

def slice : Slice := ⟨7533736235, 7537236245, 23866455313, 23878100322, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218751 := by decide +kernel

def plan : Schedule 7533736235 7537236245 23866455313 23878100322 :=
  .leaf slice bounds.1

end Direct300.S2051
