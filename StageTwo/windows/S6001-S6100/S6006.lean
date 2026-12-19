import Direct300.Schedule

namespace Direct300.S6006

def slice : Slice := ⟨20990733845, 20994070032, 69920734467, 69932378414, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208512 := by decide +kernel

def plan : Schedule 20990733845 20994070032 69920734467 69932378414 :=
  .leaf slice bounds.1

end Direct300.S6006
