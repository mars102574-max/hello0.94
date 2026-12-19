import Direct300.Schedule

namespace Direct300.S2238

def slice : Slice := ⟨8186928364, 8190414511, 26044072076, 26055717085, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217885 := by decide +kernel

def plan : Schedule 8186928364 8190414511 26044072076 26055717085 :=
  .leaf slice bounds.1

end Direct300.S2238
