import Direct300.Schedule

namespace Direct300.S8921

def slice : Slice := ⟨30627525975, 30630805661, 103862846984, 103874490931, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204981 := by decide +kernel

def plan : Schedule 30627525975 30630805661 103862846984 103874490931 :=
  .leaf slice bounds.1

end Direct300.S8921
