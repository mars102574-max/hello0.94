import Direct300.Schedule

namespace Direct300.S1896

def slice : Slice := ⟨6990267557, 6993780144, 22061478853, 22073123861, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219537 := by decide +kernel

def plan : Schedule 6990267557 6993780144 22061478853 22073123861 :=
  .leaf slice bounds.1

end Direct300.S1896
