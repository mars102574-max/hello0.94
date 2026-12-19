import Direct300.Schedule

namespace Direct300.S7278

def slice : Slice := ⟨25216170659, 25219479179, 84731838108, 84743482059, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206783 := by decide +kernel

def plan : Schedule 25216170659 25219479179 84731838108 84743482059 :=
  .leaf slice bounds.1

end Direct300.S7278
