import Direct300.Schedule

namespace Direct300.S0652

def slice : Slice := ⟨2532102277, 2535790655, 7582154698, 7593786668, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 230524 := by decide +kernel

def plan : Schedule 2532102277 2535790655 7582154698 7593786668 :=
  .leaf slice bounds.1

end Direct300.S0652
