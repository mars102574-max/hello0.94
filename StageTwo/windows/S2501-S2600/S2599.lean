import Direct300.Schedule

namespace Direct300.S2599

def slice : Slice := ⟨9441080674, 9444543311, 30247920479, 30259565488, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216415 := by decide +kernel

def plan : Schedule 9441080674 9444543311 30247920479 30259565488 :=
  .leaf slice bounds.1

end Direct300.S2599
