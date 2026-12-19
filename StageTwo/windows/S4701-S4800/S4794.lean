import Direct300.Schedule

namespace Direct300.S4794

def slice : Slice := ⟨16928047843, 16931417077, 55808267786, 55819911735, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210578 := by decide +kernel

def plan : Schedule 16928047843 16931417077 55808267786 55819911735 :=
  .leaf slice bounds.1

end Direct300.S4794
