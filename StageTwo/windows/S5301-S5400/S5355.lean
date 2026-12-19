import Direct300.Schedule

namespace Direct300.S5355

def slice : Slice := ⟨18813531071, 18816884000, 62340523401, 62352167350, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209559 := by decide +kernel

def plan : Schedule 18813531071 18816884000 62340523401 62352167350 :=
  .leaf slice bounds.1

end Direct300.S5355
