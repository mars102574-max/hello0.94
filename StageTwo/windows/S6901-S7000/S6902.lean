import Direct300.Schedule

namespace Direct300.S6902

def slice : Slice := ⟨23970749328, 23974065443, 80353713133, 80365357085, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207258 := by decide +kernel

def plan : Schedule 23970749328 23974065443 80353713133 80365357085 :=
  .leaf slice bounds.1

end Direct300.S6902
