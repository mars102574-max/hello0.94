import Direct300.Schedule

namespace Direct300.S1248

def slice : Slice := ⟨4693578068, 4697159111, 14515512742, 14527157750, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223816 := by decide +kernel

def plan : Schedule 4693578068 4697159111 14515512742 14527157750 :=
  .leaf slice bounds.1

end Direct300.S1248
