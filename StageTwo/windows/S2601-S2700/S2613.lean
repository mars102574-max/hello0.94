import Direct300.Schedule

namespace Direct300.S2613

def slice : Slice := ⟨9489552139, 9493013938, 30410950612, 30422595623, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216363 := by decide +kernel

def plan : Schedule 9489552139 9493013938 30410950612 30422595623 :=
  .leaf slice bounds.1

end Direct300.S2613
