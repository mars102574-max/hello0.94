import Direct300.Schedule

namespace Direct300.S5256

def slice : Slice := ⟨18481454637, 18484810304, 61187772412, 61199416360, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209730 := by decide +kernel

def plan : Schedule 18481454637 18484810304 61187772412 61199416360 :=
  .leaf slice bounds.1

end Direct300.S5256
