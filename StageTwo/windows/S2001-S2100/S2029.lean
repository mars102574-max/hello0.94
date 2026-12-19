import Direct300.Schedule

namespace Direct300.S2029

def slice : Slice := ⟨7456716261, 7460217992, 23610265104, 23621910115, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218859 := by decide +kernel

def plan : Schedule 7456716261 7460217992 23610265104 23621910115 :=
  .leaf slice bounds.1

end Direct300.S2029
