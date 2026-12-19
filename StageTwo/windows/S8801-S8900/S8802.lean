import Direct300.Schedule

namespace Direct300.S8802

def slice : Slice := ⟨30237130302, 30240411876, 102477217004, 102488860953, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205099 := by decide +kernel

def plan : Schedule 30237130302 30240411876 102477217004 102488860953 :=
  .leaf slice bounds.1

end Direct300.S8802
