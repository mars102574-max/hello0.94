import Direct300.Schedule

namespace Direct300.S0651

def slice : Slice := ⟨2528413628, 2532102277, 7570522728, 7582154698, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230541 := by decide +kernel

def plan : Schedule 2528413628 2532102277 7570522728 7582154698 :=
  .leaf slice bounds.1

end Direct300.S0651
