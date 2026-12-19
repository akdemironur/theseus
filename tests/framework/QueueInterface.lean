import Theseus.Applications.QueueResults
import Theseus.Library.Queue.Results
import Theseus.Library.Concurrent.FifoResults

open Theseus Library

example : type_of% (@Queue.construct_certified) := @Applications.Bounded.construct
example : type_of% (@Queue.push_certified) := @Applications.Bounded.push
example : type_of% (@Queue.pop_certified) := @Applications.Bounded.pop
example : type_of% (@Queue.size_certified) := @Applications.Bounded.size
example : type_of% (@Queue.destroy_certified) := @Applications.Bounded.destroy
example : type_of% (@Queue.implementation) := @Applications.Bounded.implementation
example : type_of% (@Queue.certified) := @Applications.Bounded.certified

example : type_of% (@Queue.verifiedA) := @Applications.Bounded.verifiedA
example : type_of% (@Queue.verifiedB) := @Applications.Bounded.verifiedB
example : type_of% (@Queue.safeA) := @Applications.Bounded.safeA
example : type_of% (@Queue.safeB) := @Applications.Bounded.safeB
example : type_of% (@Queue.exactA) := @Applications.Bounded.exactA
example : type_of% (@Queue.exactB) := @Applications.Bounded.exactB

example : type_of% (@Concurrent.FIFO.verified) := @Applications.Bounded.verified
example : type_of% (@Concurrent.FIFO.safety) := @Applications.Bounded.safety
example : type_of% (@Concurrent.FIFO.linearizable) := @Applications.Bounded.linearizable
example : type_of% (@Concurrent.FIFO.clean) := @Applications.Bounded.clean
example : type_of% (@Concurrent.FIFO.exactResult) := @Applications.Bounded.exactParallel
