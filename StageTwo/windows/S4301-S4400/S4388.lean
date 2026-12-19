import Direct300.Schedule

namespace Direct300.S4388

def slice : Slice := ⟨15557505728, 15560888111, 51080824327, 51092468276, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211399 := by decide +kernel

def plan : Schedule 15557505728 15560888111 51080824327 51092468276 :=
  .leaf slice bounds.1

end Direct300.S4388
