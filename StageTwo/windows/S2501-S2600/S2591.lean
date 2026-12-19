import Direct300.Schedule

namespace Direct300.S2591

def slice : Slice := ⟨9413377410, 9416840528, 30154760406, 30166405412, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 216445 := by decide +kernel

def plan : Schedule 9413377410 9416840528 30154760406 30166405412 :=
  .leaf slice bounds.1

end Direct300.S2591
