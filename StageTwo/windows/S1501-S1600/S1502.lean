import Direct300.Schedule

namespace Direct300.S1502

def slice : Slice := ⟨5599155446, 5602705844, 17473345136, 17484990145, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221900 := by decide +kernel

def plan : Schedule 5599155446 5602705844 17473345136 17484990145 :=
  .leaf slice bounds.1

end Direct300.S1502
