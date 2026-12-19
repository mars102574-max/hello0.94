import Direct300.Schedule

namespace Direct300.S2038

def slice : Slice := ⟨7488229011, 7491730036, 23715070190, 23726715201, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218815 := by decide +kernel

def plan : Schedule 7488229011 7491730036 23715070190 23726715201 :=
  .leaf slice bounds.1

end Direct300.S2038
