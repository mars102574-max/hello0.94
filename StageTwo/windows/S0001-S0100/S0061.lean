import Direct300.Schedule

namespace Direct300.S0061

def slice : Slice := ⟨266420822, 270516888, 702295215, 713749493, 11454278⟩

theorem bounds : slice.Valid ∧ slice.pages = 256005 := by decide +kernel

def plan : Schedule 266420822 270516888 702295215 713749493 :=
  .leaf slice bounds.1

end Direct300.S0061
