import Direct300.Schedule

namespace Direct300.S2598

def slice : Slice := ⟨9437617977, 9441080674, 30236275471, 30247920479, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216419 := by decide +kernel

def plan : Schedule 9437617977 9441080674 30236275471 30247920479 :=
  .leaf slice bounds.1

end Direct300.S2598
